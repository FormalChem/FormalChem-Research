#pragma once
#include "matrix.hpp"

#include <map>
#include <numeric>
#include <vector>

struct Target { int d, n, m, priority; };
using Spectrum = std::array<double, max_d>;
using Point = std::vector<double>;

struct Cycle {
    std::array<int, max_m> edges{};
    int multiplicity = 0;
};
struct CycleGroup {
    std::array<int, max_m> vertices{};
    std::vector<Cycle> cycles;
};

class Cycles {
    Target target;
    std::vector<CycleGroup> groups;
    std::array<double, max_n+1> factors{};
    double compositions;

    static std::array<double, max_n+1> homogeneous(const std::array<double, max_m>& a, int n, int m) {
        std::array<double, max_n+1> h{};
        h[0] = 1;
        for (int i=0; i<m; ++i)
            for (int k=1; k<=n; ++k) h[k] += a[i] * h[k-1];
        return h;
    }

    static double derivative(const std::array<double, max_n+1>& h, double a, int n) {
        double value = h[0];
        for (int k=1; k<n; ++k) value = value*a + h[k];
        return value;
    }

    static double exp_remainder(double z) {
        if (std::abs(z) > 0.002) return std::expm1(z)-z;
        return z*z*(0.5 + z*(1./6 + z*(1./24 + z*(1./120 + z*(1./720 + z/5040)))));
    }

    double weight(const CycleGroup& group, const Spectrum& x, const Spectrum& a,
                  const Spectrum& xn, std::array<double, max_m>& gradient) const {
        const auto [d,n,m,priority] = target;
        const auto& v = group.vertices;
        if (x[v[0]] == x[v[m-1]]) {
            bool constant = true;
            for (int i=1; i<m; ++i) constant &= x[v[i]] == x[v[0]];
            if (constant) return 0;
        }
        std::array<double,max_m> diff{};
        double mean = 0, largest_diff = 0;
        bool positive = x[v[0]] > 0;
        for (int i=1; i<m; ++i) {
            positive &= x[v[i]] > 0;
            largest_diff = std::max(largest_diff, std::abs(x[v[i]] - x[v[0]]));
        }
        if (positive && largest_diff < 0.05*x[v[0]]) {
            for (int i=1; i<m; ++i) {
                diff[i] = m*std::log1p((x[v[i]] - x[v[0]])/x[v[0]]);
                mean += diff[i] / m;
            }
            std::array<double,max_m> delta{}, remaining{};
            double h1 = 0;
            for (int i=0; i<m; ++i) {
                delta[i] = std::expm1(diff[i]-mean);
                h1 += exp_remainder(diff[i]-mean);
            }
            auto h = homogeneous(delta,n,m);
            h[1] = h1;
            double sum = 0;
            for (int k=1; k<=n; ++k) sum += factors[k] * h[k];
            double q_mean = 0;
            for (int i=0; i<m; ++i) {
                remaining[i] = factors[1]*delta[i];
                for (int k=2; k<=n; ++k)
                    remaining[i] += (1+delta[i])*factors[k]*derivative(h,delta[i],k);
                q_mean += remaining[i]/m;
            }
            double scale = xn[v[0]] == 0 ? 0 : ipow(xn[v[0]],m)*std::exp(n*mean);
            for (int i=0; i<m; ++i)
                gradient[i] = scale * (n*sum + m*(remaining[i]-q_mean)) / x[v[i]];
            return scale*sum;
        }

        std::array<double,max_m> inputs{};
        double geometric = 1;
        for (int i=0; i<m; ++i) {
            inputs[i] = a[v[i]];
            geometric *= xn[v[i]];
        }
        auto h = homogeneous(inputs,n,m);
        for (int i=0; i<m; ++i) {
            double other = 1;
            for (int j=0; j<m; ++j)
                if (i!=j) other *= xn[v[j]];
            gradient[i] = m*ipow(x[v[i]],m-1)*derivative(h,inputs[i],n)/compositions
                        - n*ipow(x[v[i]],n-1)*other;
        }
        return h[n]/compositions - geometric;
    }

public:
    explicit Cycles(Target t) : target(t), compositions(choose(t.n+t.m-1,t.m-1)) {
        std::map<std::array<int,max_m>, std::map<std::array<int,max_m>,int>> counts;
        const int tuples = ipow(t.d,t.m);
        for (int index=0; index<tuples; ++index) {
            std::array<int,max_m> tuple{}, canonical{};
            int code = index;
            for (int j=0; j<t.m; ++j) { tuple[j] = code % t.d; code /= t.d; }
            canonical = tuple;
            for (int j=0; j<t.m; ++j) {
                for (int direction : {-1, 1}) {
                    std::array<int,max_m> transformed{};
                    for (int k=0; k<t.m; ++k)
                        transformed[k] = tuple[(j + direction*k + t.m) % t.m];
                    canonical = std::min(canonical, transformed);
                }
            }
            std::array<int, max_m> sorted{};
            int cursor = 0;
            for (int i=0; i<t.d; ++i)
                for (int k=0; k<t.m; ++k)
                    if (tuple[k]==i) sorted[cursor++]=i;
            ++counts[sorted][canonical];
        }
        for (const auto& [vertices, cycles] : counts) {
            CycleGroup group{vertices,{}};
            for (const auto& [cycle, multiplicity] : cycles) {
                Cycle canonical;
                canonical.multiplicity = multiplicity;
                for (int i=0; i<t.m; ++i)
                    canonical.edges[i] = cycle[i]*t.d + cycle[(i+1)%t.m];
                group.cycles.push_back(canonical);
            }
            groups.push_back(std::move(group));
        }
        for (int k=1; k<=t.n; ++k)
            factors[k] = double(choose(t.n,k))/choose(k+t.m-1,t.m-1);
    }

    double lhs(const Spectrum& a, const Mat& b) const {
        double sum = 0;
        for (const auto& group : groups) {
            std::array<double,max_m> x{};
            for (int j=0; j<target.m; ++j) x[j] = a[group.vertices[j]];
            double coefficient = homogeneous(x,target.n,target.m)[target.n]/compositions;
            for (const auto& cycle : group.cycles) {
                Complex product = 1;
                for (int j=0; j<target.m; ++j) product *= b.entries[cycle.edges[j]];
                sum += coefficient*cycle.multiplicity*product.real();
            }
        }
        return sum;
    }

    double delta(const Spectrum& x, const Spectrum& a, const Spectrum& xn,
                 const Mat& b, Spectrum& dx, Mat& db) const {
        double numerator = 0, correction = 0;
        for (const auto& group : groups) {
            if (group.vertices[0] == group.vertices[target.m-1]) continue;
            std::array<double,max_m> dx_group{};
            double w = weight(group,x,a,xn,dx_group);
            double product_sum = 0;
            for (const auto& cycle : group.cycles) {
                std::array<Complex,max_m+1> prefix{};
                prefix[0] = cycle.multiplicity;
                for (int k=0; k<target.m; ++k) prefix[k+1] = prefix[k]*b.entries[cycle.edges[k]];
                product_sum += prefix[target.m].real();
                Complex suffix = w;
                for (int k=target.m-1; k>=0; --k) {
                    db.entries[cycle.edges[k]] += std::conj(prefix[k]*suffix);
                    suffix *= b.entries[cycle.edges[k]];
                }
            }
            const double y = w*product_sum - correction;
            const double next = numerator + y;
            correction = (next-numerator)-y;
            numerator = next;
            for (int j=0; j<target.m; ++j) dx[group.vertices[j]] += dx_group[j]*product_sum;
        }
        db = hermitian_part(db);
        return numerator;
    }

    static Mat hermitian_part(const Mat& matrix) {
        Mat result(matrix.d);
        for (int i=0; i<matrix.d; ++i)
            for (int j=0; j<matrix.d; ++j)
                result(i,j) = (matrix(i,j)+std::conj(matrix(j,i)))*0.5;
        return result;
    }
};

template<class R> Matrix<R> gram(const std::vector<R>& v, int d, int rank, bool complex) {
    Matrix<R> b(d);
    const int stride = complex ? 2 : 1;
    for (int k=0; k<rank; ++k) {
        std::array<std::complex<R>,max_d> row{};
        for (int i=0; i<d; ++i) {
            int offset = (k*d+i)*stride;
            row[i] = {v[offset], complex ? v[offset+1] : R(0)};
        }
        for (int i=0; i<d; ++i)
            for (int j=i; j<d; ++j) b(i,j) += std::conj(row[i])*row[j];
    }
    for (int i=0; i<d; ++i) {
        b(i,i) = b(i,i).real();
        for (int j=i+1; j<d; ++j) b(j,i) = std::conj(b(i,j));
    }
    return b;
}

template<class R> Matrix<R> unpack(const std::vector<R>& p, int offset, int d, bool complex) {
    Matrix<R> b(d);
    for (int i=0; i<d; ++i) b(i,i) = p[offset++];
    for (int i=0; i<d; ++i)
        for (int j=i+1; j<d; ++j) {
            R real = p[offset++];
            R imag = complex ? p[offset++] : R(0);
            b(i,j) = {real,imag};
            b(j,i) = std::conj(b(i,j));
        }
    return b;
}

inline void pack(const Mat& b, bool complex, Point& p) {
    for (int i=0; i<b.d; ++i) p.push_back(b(i,i).real());
    for (int i=0; i<b.d; ++i)
        for (int j=i+1; j<b.d; ++j) {
            p.push_back(b(i,j).real());
            if (complex) p.push_back(b(i,j).imag());
        }
}

inline double commutator(const Spectrum& a, const Mat& b) {
    double aa=0, bb=0, cc=0;
    for (int i=0; i<b.d; ++i) {
        aa += a[i]*a[i];
        for (int j=0; j<b.d; ++j) {
            double square = std::norm(b(i,j));
            bb += square;
            cc += ipow(a[i]-a[j],2)*square;
        }
    }
    return aa*bb > 0 ? std::sqrt(cc/(aa*bb)) : 0;
}

struct Evaluation {
    double value = std::numeric_limits<double>::infinity();
    double lhs = 0, rhs = 0, delta = 0, comm = 0;
    Point grad;
    Mat b;
    double ratio_lhs() const { return lhs > 0 ? delta/lhs : value; }
};

struct Objective {
    Target t;
    const Cycles& cycles;
    bool exponential, complex;
    int rank;

    Evaluation polynomial(const Point& p) const {
        const auto [d,n,m,priority] = t;
        Evaluation e;
        e.grad.resize(p.size());
        Spectrum x{}, a{}, xn{}, dx{};
        for (int i=0; i<d; ++i) {
            x[i] = p[i];
            a[i] = ipow(x[i],m);
            xn[i] = ipow(x[i],n);
        }
        Point v(p.begin()+d,p.end());
        e.b = gram(v,d,rank,complex);
        double scale = trace(e.b);
        if (!(scale > 0)) return e;
        for (auto& entry : e.b.entries) entry /= scale;
        e.comm = commutator(a,e.b);
        Mat db(d), weighted = e.b;
        for (int i=0; i<d; ++i)
            for (int j=0; j<d; ++j) weighted(i,j) *= xn[i];
        Mat power = weighted;
        for (int k=2; k<m; ++k) power = power*weighted;
        e.rhs = trace(power*weighted);
        e.delta = cycles.delta(x,a,xn,e.b,dx,db);
        e.lhs = e.rhs+e.delta;
        const double divisor = e.lhs;
        e.value = e.delta/divisor;
        if (!(divisor > 0) || !(e.rhs >= 0) || !std::isfinite(e.value)) {
            e.value = std::numeric_limits<double>::infinity();
            return e;
        }
        Mat bpower = e.b*power;
        for (int i=0; i<d; ++i) {
            e.grad[i] = ((1-e.value)*dx[i]-e.value*m*n*ipow(x[i],n-1)*bpower(i,i).real())/divisor;
            for (int j=0; j<d; ++j)
                db(i,j) = ((1-e.value)*db(i,j)-e.value*m*power(i,j)*xn[j])/divisor;
        }
        db = Cycles::hermitian_part(db);
        double radial = 0;
        for (int i=0; i<d*d; ++i) radial += (std::conj(db.entries[i])*e.b.entries[i]).real();
        const int stride = complex ? 2 : 1;
        for (int row=0; row<rank; ++row) {
            for (int i=0; i<d; ++i) {
                Complex gradient = 0;
                for (int k=0; k<d; ++k) {
                    int j = (row*d+k)*stride;
                    gradient += Complex(v[j],complex ? v[j+1] : 0)*db(k,i);
                }
                int offset = (row*d+i)*stride;
                gradient -= radial*Complex(v[offset],complex ? v[offset+1] : 0);
                gradient *= 2/scale;
                e.grad[d+offset] = gradient.real();
                if (complex) e.grad[d+offset+1] = gradient.imag();
            }
        }
        return e;
    }

    Evaluation logarithmic(const Point& p) const {
        const auto [d,n,m,priority] = t;
        Evaluation e;
        e.grad.resize(p.size());
        auto beta = unpack(p,d,d,complex);
        const auto be = eigen(beta);
        const double shift = eigen_max(be);
        Spectrum a{}, b_exp{}, rhs_exp{};
        Mat h(d);
        for (int i=0; i<d; ++i) {
            a[i] = std::exp(p[i]);
            b_exp[i] = std::exp(be.values[i]-shift);
            for (int j=0; j<d; ++j) h(i,j) = double(m)*beta(i,j);
            h(i,i) += n*p[i]-m*shift;
        }
        e.b = spectral(be,b_exp);
        e.comm = commutator(a,e.b);
        const auto he = eigen(h);
        for (int i=0; i<d; ++i) { rhs_exp[i] = std::exp(he.values[i]); e.rhs += rhs_exp[i]; }
        if (!(e.rhs > 0)) return e;
        const auto exp_h = spectral(he,rhs_exp);
        const auto f = coefficients(n+m-1,m,a,e.b);
        const double normalize = 1.0/choose(n+m,m);
        const double dnormalize = (n+m)*normalize;
        e.lhs = trace(e.b*f[m-1]);
        for (int i=0; i<d; ++i) e.lhs += a[i]*f[m](i,i).real();
        e.lhs *= normalize;
        e.delta = e.lhs-e.rhs;
        e.value = e.delta/e.rhs;
        auto rotated = adjoint(be.vectors)*f[m-1]*be.vectors;
        const double lr = e.lhs/e.rhs;
        for (int i=0; i<d; ++i) {
            e.grad[i] = (dnormalize*a[i]*f[m](i,i).real()-lr*n*exp_h(i,i).real())/e.rhs;
            for (int j=0; j<d; ++j) {
                const double dist = std::abs(be.values[i]-be.values[j]);
                const double divided = dist == 0 ? b_exp[i]
                    : std::max(b_exp[i],b_exp[j])*(-std::expm1(-dist))/dist;
                rotated(i,j) *= dnormalize*divided;
            }
        }
        auto gb = be.vectors*rotated*adjoint(be.vectors);
        for (int i=0; i<d; ++i)
            for (int j=0; j<d; ++j) gb(i,j) = (gb(i,j)-lr*m*exp_h(i,j))/e.rhs;
        gb = Cycles::hermitian_part(gb);
        int k=d;
        for (int i=0; i<d; ++i) e.grad[k++] = gb(i,i).real();
        for (int i=0; i<d; ++i)
            for (int j=i+1; j<d; ++j) {
                e.grad[k++] = 2*gb(i,j).real();
                if (complex) e.grad[k++] = 2*gb(i,j).imag();
            }
        return e;
    }

    Evaluation operator()(const Point& p) const {
        return exponential ? logarithmic(p) : polynomial(p);
    }
};

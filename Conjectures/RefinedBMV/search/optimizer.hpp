#pragma once
#include "objective.hpp"

#include <deque>
#include <random>

using Random = std::mt19937_64;

struct Bounds {
    Point lo, hi;
    void project(Point& p) const {
        for (std::size_t i=0; i<p.size(); ++i) p[i] = std::clamp(p[i],lo[i],hi[i]);
    }
};
struct Configuration {
    bool exponential, complex, constrained;
    int rank, regime, seed;
};
constexpr std::array<const char*,5> regimes{
    "general", "singular", "near_singular", "perturbative", "hierarchy"};
constexpr std::array<const char*,6> seeds{
    "random", "negative_equicorrelation", "phase_cycle", "tridiagonal", "sparse", "near_orthogonal"};
constexpr double commutator_min = .05;
constexpr double rank_relative_tolerance = 1e-10;
constexpr double verify_threshold = 1e-9;

inline double uniform(Random& rng) { return std::generate_canonical<double,53>(rng); }

inline Mat structured_seed(int d, int seed, bool complex, Random& rng) {
    Mat b = identity<double>(d);
    if (seed==1) {
        for (int i=0; i<d; ++i)
            for (int j=0; j<d; ++j)
                if (i!=j) b(i,j) = -1./(d-1);
    } else {
        for (int i=0; i<d-(seed==3); ++i) {
            int j = (i+1)%d;
            Complex phase = complex ? std::polar(1.,6.283185307179586*uniform(rng))
                                    : Complex(uniform(rng)>.5 ? 1 : -1);
            b(i,j) = .46*phase;
            b(j,i) = std::conj(b(i,j));
        }
    }
    return b;
}

inline std::pair<Point,Bounds> initialize(Target t, Configuration cfg, Random& rng) {
    const int d = t.d, stride = cfg.complex ? 2 : 1;
    Point p(d);
    Bounds b{Point(d,.01),Point(d,1.)};
    b.lo[d-1] = 1.;
    double epsilon = std::pow(10.,-3+2*uniform(rng));
    for (int i=0; i<d; ++i) {
        if (cfg.regime==3) b.lo[i] = std::max(b.lo[i],1.-epsilon);
        if (cfg.regime==4 && i<d-1) {
            b.lo[i] = std::pow(10.,-7.+6.*i/(d-1));
            b.hi[i] = std::pow(10.,-7.+6.*(i+1)/(d-1));
        }
        if (cfg.regime==4) {
            p[i] = b.lo[i]*std::pow(b.hi[i]/b.lo[i],uniform(rng));
        } else {
            p[i] = b.lo[i] + (b.hi[i]-b.lo[i])*uniform(rng);
        }
    }
    if (cfg.regime==1 || cfg.regime==2)
        p[0] = b.lo[0] = b.hi[0] = cfg.regime==1 ? 0. : 1e-4;

    Point v(cfg.rank*d*stride);
    std::normal_distribution<double> normal;
    if (cfg.seed>=1 && cfg.seed<=3) {
        const auto eig = eigen(structured_seed(d,cfg.seed,cfg.complex,rng));
        std::array<int,max_d> order{};
        std::iota(order.begin(),order.end(),0);
        std::stable_sort(order.begin(),order.begin()+d,[&](int i,int j) { return eig.values[i]>eig.values[j]; });
        for (int i=0; i<cfg.rank; ++i) {
            const double weight = std::sqrt(std::max(eig.values[order[i]],1e-8));
            for (int j=0; j<d; ++j) {
                const Complex entry = weight*std::conj(eig.vectors(j,order[i]));
                const int k = (i*d+j)*stride;
                v[k] = entry.real();
                if (cfg.complex) v[k+1] = entry.imag();
            }
        }
    } else {
        for (int i=0; i<cfg.rank; ++i) {
            for (int j=0; j<d; ++j) {
                double weight = 1.;
                if (cfg.seed==4 && j!=i && j!=(i+1)%d) weight = 0.;
                if (cfg.seed==5) weight = (i<2 && j%2==i) || (i>=2 && i==j) ? 1. : .002;
                const int k = (i*d+j)*stride;
                v[k] = weight*normal(rng);
                if (cfg.complex) v[k+1] = weight*normal(rng);
            }
            if (cfg.seed==5 && i>=2) {
                for (int k=i*d*stride; k<(i+1)*d*stride; ++k) v[k] *= .03;
            }
        }
    }

    if (cfg.exponential) {
        for (int i=0; i<d; ++i) {
            p[i] = t.m*std::log(std::max(p[i],1e-6));
            b.lo[i] = t.m*std::log(std::max(b.lo[i],1e-6));
            b.hi[i] = t.m*std::log(std::max(b.hi[i],1e-6));
            // The exponential model represents a singular A by a finite, positive limit point.
            if (cfg.regime==1 && i==0) p[i] = b.lo[i] = b.hi[i] = t.m*std::log(1e-7);
        }
        auto eig = eigen(gram(v,d,cfg.rank,cfg.complex));
        double top = eigen_max(eig);
        Spectrum logs{};
        for (int i=0; i<d; ++i) logs[i] = std::log(std::max(eig.values[i]/top,std::exp(-10.)))+5;
        pack(spectral(eig,logs),cfg.complex,p);
        b.lo.resize(p.size(),-12.);
        b.hi.resize(p.size(),12.);
    } else {
        double norm = std::sqrt(std::inner_product(v.begin(),v.end(),v.begin(),0.));
        for (double entry : v) p.push_back(entry/norm);
        b.lo.resize(p.size(),-8.);
        b.hi.resize(p.size(),8.);
    }
    return {std::move(p),std::move(b)};
}

inline int numerical_rank(const Mat& b) {
    auto e = eigen(b);
    const auto limit = eigen_max(e)*rank_relative_tolerance;
    return int(std::count_if(e.values.begin(),e.values.begin()+b.d,
                             [=](double v) { return v>limit; }));
}

inline double dot(const Point& a, const Point& b) {
    return std::inner_product(a.begin(),a.end(),b.begin(),0.);
}

inline Point difference(const Point& a, const Point& b) {
    Point result(a.size());
    for (std::size_t i=0; i<a.size(); ++i) result[i] = a[i]-b[i];
    return result;
}

inline void axpy(Point& a, double k, const Point& b) {
    for (std::size_t i=0; i<a.size(); ++i) a[i] += k*b[i];
}

struct Minimum {
    Point p;
    Evaluation e;
};

struct Restart {
    Minimum overall, noncommuting;
    std::vector<Minimum> material_negative;
    int evaluations=0, invalid=0;
};

inline bool feasible(const Evaluation& e) {
    return e.comm>commutator_min+1e-12 && numerical_rank(e.b)>=2;
}

struct Optimizer {
    const Objective& objective;
    const Bounds& bounds;
    bool constrained;
    Restart result;
    double most_negative = -1e-11;

    Evaluation evaluate(const Point& p) {
        auto e = objective(p);
        ++result.evaluations;
        if (!std::isfinite(e.value)) {
            ++result.invalid;
            return e;
        }
        if (e.value<result.overall.e.value) result.overall = {p,e};
        if (e.value<result.noncommuting.e.value && feasible(e)) result.noncommuting = {p,e};
        if (e.ratio_lhs()<most_negative) {
            result.material_negative.push_back({p,e});
            most_negative = e.ratio_lhs();
        }
        return e;
    }

    bool valid(const Evaluation& e) const {
        return std::isfinite(e.value) && (!constrained || feasible(e));
    }

    void lbfgs(Point& p, Evaluation& e, int iterations) {
        struct Update { Point s,y; double curvature; };
        std::deque<Update> history;
        for (int iter=0; iter<iterations; ++iter) {
            Point projected = e.grad;
            for (std::size_t i=0; i<p.size(); ++i) {
                if ((p[i]<=bounds.lo[i] && projected[i]>0) ||
                    (p[i]>=bounds.hi[i] && projected[i]<0) || bounds.lo[i]==bounds.hi[i])
                    projected[i]=0;
            }
            if (dot(projected,projected)<1e-28) break;
            Point direction = projected;
            std::array<double,7> alpha{};
            for (int i=int(history.size())-1; i>=0; --i) {
                const auto& entry = history[i];
                alpha[i] = dot(entry.s,direction)/entry.curvature;
                axpy(direction,-alpha[i],entry.y);
            }
            if (!history.empty()) {
                const auto& last=history.back();
                double scale=std::clamp(last.curvature/dot(last.y,last.y),1e-7,1e5);
                for (double& value : direction) value*=scale;
            }
            for (std::size_t i=0; i<history.size(); ++i) {
                const auto& entry = history[i];
                axpy(direction,alpha[i]-dot(entry.y,direction)/entry.curvature,entry.s);
            }
            for (std::size_t i=0; i<p.size(); ++i) {
                if ((p[i]<=bounds.lo[i] && direction[i]>0) ||
                    (p[i]>=bounds.hi[i] && direction[i]<0) || bounds.lo[i]==bounds.hi[i])
                    direction[i]=0;
            }
            if (dot(direction,projected)<=0) direction=projected;

            bool accepted=false;
            for (double step=1.; step>=std::ldexp(1.,-20); step*=.5) {
                Point proposal=p;
                axpy(proposal,-step,direction);
                bounds.project(proposal);
                auto s=difference(proposal,p);
                double predicted = dot(s,e.grad);
                if (!(predicted<0)) continue;
                auto next=evaluate(proposal);
                if (!valid(next) || next.value>e.value+1e-4*predicted) continue;
                auto y=difference(next.grad,e.grad);
                double curvature=dot(s,y);
                if (curvature>1e-12*std::sqrt(dot(s,s)*dot(y,y))) {
                    if (history.size()==alpha.size()) history.pop_front();
                    history.push_back({std::move(s),std::move(y),curvature});
                }
                p=std::move(proposal);
                e=std::move(next);
                accepted=true;
                break;
            }
            if (!accepted) break;
        }
    }

    Restart run(Point p, Random& rng, int effort) {
        auto e=evaluate(p);
        std::normal_distribution<double> normal;
        for (int attempt=0; !valid(e) && attempt<10; ++attempt) {
            Point proposal=p;
            for (std::size_t i=0; i<p.size(); ++i)
                proposal[i]+=.08*(bounds.hi[i]-bounds.lo[i])*normal(rng);
            bounds.project(proposal);
            auto next=evaluate(proposal);
            if (valid(next)) { p=std::move(proposal); e=std::move(next); }
        }
        if (!valid(e)) return std::move(result);
        lbfgs(p,e,effort);
        const double initial_temperature=std::clamp(std::abs(e.value)*.2,1e-10,.05);
        const int trials=std::max(12,effort/2);
        for (int k=0; k<trials; ++k) {
            double cooling=std::pow(.015,double(k)/trials);
            Point proposal=p;
            if (k%4==0) {
                for (std::size_t i=0; i<p.size(); ++i)
                    proposal[i]+=.09*cooling*std::min(2.,bounds.hi[i]-bounds.lo[i])*normal(rng);
            } else {
                auto i=std::size_t(rng()%p.size());
                proposal[i]+=.25*cooling*std::min(2.,bounds.hi[i]-bounds.lo[i])*normal(rng);
            }
            bounds.project(proposal);
            if (proposal==p) continue;
            auto next=evaluate(proposal);
            if (valid(next) && (next.value<e.value ||
                uniform(rng)<std::exp((e.value-next.value)/(initial_temperature*cooling)))) {
                p=std::move(proposal);
                e=std::move(next);
            }
        }
        const auto& best = constrained ? result.noncommuting : result.overall;
        p=best.p;
        e=best.e;
        lbfgs(p,e,std::max(8,effort/2));
        return std::move(result);
    }
};

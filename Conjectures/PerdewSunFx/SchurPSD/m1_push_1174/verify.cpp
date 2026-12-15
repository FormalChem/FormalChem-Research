#ifdef __clang__
#pragma STDC FP_CONTRACT OFF
#endif
#ifdef __FAST_MATH__
#error "verify.cpp must be compiled without -ffast-math to preserve IEEE-754 outward rounding"
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Integer = long long;
struct I {
    double lo, hi;
    I(double x=0):lo(x),hi(x) {}
    I(double a,double b):lo(a),hi(b) {}
};

// Binary64 outward enclosure. The relative widening covers rounding to
// nearest and the additive minimum normal covers underflow.
constexpr double epsilon=0x1p-52, tiny=0x1p-1022;
I enclosure(double a, double b) {
    if (!std::isfinite(a) || !std::isfinite(b)) throw std::runtime_error("non-finite interval endpoint");
    return {a-(std::abs(a)*epsilon+tiny), b+(std::abs(b)*epsilon+tiny)};
}
I operator+(I a,I b) { return enclosure(a.lo+b.lo,a.hi+b.hi); }
I operator-(I a) { return {-a.hi,-a.lo}; }
I operator-(I a,I b) { return a+-b; }
I operator*(I a,I b) {
    if ((a.lo==0 && a.hi==0)||(b.lo==0 && b.hi==0)) return 0;
    auto [lo,hi]=std::minmax({a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi});
    return enclosure(lo,hi);
}
I operator/(I a,I b) {
    if (b.lo<=0 && b.hi>=0) throw std::runtime_error("interval division through zero");
    return a*enclosure(1/b.hi,1/b.lo);
}
I positive(I a) { return {std::max(0.0,a.lo),std::max(0.0,a.hi)}; }
I power(I x,int n) {
    I y=1;
    while (n--) y=y*x;
    return y;
}
I root(I a) {
    if (a.hi<0) throw std::runtime_error("negative square root");
    return positive(enclosure(std::sqrt(std::max(0.0,a.lo)),std::sqrt(a.hi)));
}
double abs_upper(I a) { return std::max(std::abs(a.lo),std::abs(a.hi)); }

#ifdef MELLIN_PRECISE_EXP
I reduced_exp(double x) {
    // 0 <= x <= 1. The alternating remainder after degree 20 is
    // <= 1/21!. Each Horner stage is 1 - x*next/j. Rounding errors
    // propagate by at most 1/j; their total is enclosed by 2^-46.
    double a=1;
    for (int j=20;j>=1;--j) a=1-x*a/j;
    return enclosure(a-0x1p-46,a+0x1p-46);
}
#endif

I exp_point(double x) {
    if (x<=0) return 1;
    if (x>=64) return {0,std::ldexp(1,-static_cast<int>(std::min(1022.0,x)))};
#ifdef MELLIN_PRECISE_EXP
    static const auto integer=[] {
        std::array<I,64> data{};
        data[0]=1;
        I step=reduced_exp(1);
        for (int j=1;j<64;++j) data[j]=data[j-1]*step;
        return data;
    }();
    int k=static_cast<int>(x);
    // x-k is exact in binary64 by Sterbenz's lemma (or k = 0).
    return positive(integer[k]*reduced_exp(x-k));
#else
    // Taylor remainder below 2^-70 at |x/512| <= 1/8. The 36
    // Horner operations and nine squarings give relative error < 2^-34.
    double y=x*0x1p-9, e=1;
    for (int j=12;j>=1;--j) e=1-y*e/j;
    for (int j=0;j<9;++j) e*=e;
    return enclosure(e*(1-0x1p-34),e*(1+0x1p-34));
#endif
}
I decay(I x) {
    if (x.lo<0) throw std::runtime_error("negative decay argument");
    return {exp_point(x.hi).lo,exp_point(x.lo).hi};
}

constexpr int polynomial[6][6]{
    {1},{3,-1},{15,-10,1},{105,-105,21,-1},
    {945,-1260,378,-36,1},{10395,-17325,6930,-990,55,-1}
};
constexpr int normal[6]{1732051,1000000,447214,169031,56344,16988};
I evaluate_poly(I x,int n,bool absolute) {
    I value=absolute?std::abs(polynomial[n][n]):polynomial[n][n];
    for (int j=n-1;j>=0;--j)
        value=value*x+(absolute?std::abs(polynomial[n][j]):polynomial[n][j]);
    return value;
}

struct Term { I p2,q2,pq,w; int m,n; };
struct Bounds { I lo_v,hi_v,signed_w,abs_w,t_cauchy; };
struct Box { double tl,th,ul,uh; int depth; };
struct Slab { double tl,th,tail; };
std::vector<Term> terms;
std::vector<I> knots, heights;
I alpha;
std::atomic<long long> total{0}, leaves{0};
std::atomic<int> deepest{0};
std::atomic<bool> failed{false};
std::mutex logs;
std::ofstream cover;
long long box_limit=5000000;
#ifndef MELLIN_MAX_DEPTH
#define MELLIN_MAX_DEPTH 42
#endif
bool check_jets=false;
constexpr double theta_start=0x1p-13;

int segment(double x) {
    auto it=std::upper_bound(knots.begin(),knots.end(), x,
                            [](double a,I b){return a<b.lo;});
    return std::max(0,int(it-knots.begin())-1);
}
I slope(int j) {
    return j+1<int(knots.size())?(heights[j+1]-heights[j])/(knots[j+1]-knots[j]):I(0);
}
I h_at(double x) {
    int j=segment(x);
    double lo=INFINITY,hi=-INFINITY;
    for (int k=std::max(0,j-1);k<=std::min(j+1,int(knots.size())-1);++k) {
        if ((k==0 || x>=knots[k].lo)&&(k+1==int(knots.size())||x<=knots[k+1].hi)) {
            I result=k+1==int(knots.size())?I(0):heights[k]+slope(k)*(I(x)-knots[k]);
            lo=std::min(lo,result.lo);
            hi=std::max(hi,result.hi);
        }
    }
    if (lo>hi) throw std::runtime_error("h lookup failed");
    return {lo,hi};
}
std::pair<I,I> lower_line(I domain) {
    I m=slope(segment((domain.lo+domain.hi)*.5)).lo;
    double c=std::min((h_at(domain.lo)-m*domain.lo).lo,(h_at(domain.hi)-m*domain.hi).lo);
    int a=segment(domain.lo);
    for (int j=a;j<int(knots.size())&&knots[j].lo<=domain.hi;++j)
        if (knots[j].hi>=domain.lo) c=std::min(c,(heights[j]-m*knots[j]).lo);
    return {c,m};
}

std::vector<Bounds> prepare(double tl,double th) {
    std::vector<Bounds> info;
    info.reserve(terms.size());
    I lo=tl,hi=th;
    I lo2=lo*lo,hi2=hi*hi;
    for (const Term& g:terms) {
        I d0=g.p2+g.q2*lo2,d1=g.p2+g.q2*hi2;
        I r0=2*g.pq/d0,r1=2*g.pq/d1;
        I v0=g.p2*g.q2*lo2/d0,v1=g.p2*g.q2*hi2/d1;
        I r=I(r1.lo,r0.hi);
        I w=2*g.w*power(I(tl,th),g.m+5)*power(r,g.n+1)*root(r);
        // A t-disc of radius tl/4 has |z^2/t^2-1| <= 9/16 and
        // beta = q^2*t^2/(p^2+q^2*t^2). v(z)/v(t)=(1+delta)/(1+beta*delta)
        // differs from one by <= 9/16. |R(z)| <= (16/7)*R(t).
        I radius_r=r0*(I(16)/7);
        I tw=2*I(abs_upper(g.w))*power(hi+lo/4,g.m+5)*power(radius_r,g.n+1)*root(radius_r);
        info.push_back({v0,v1,w,I(abs_upper(w)),tw});
    }
    return info;
}

// |Q_n(x) exp(-x/2)| <= Q_n(0) follows by the Fourier integral.
// The polynomial envelope is monotone when every monomial is maximized
// separately for x >= v_min*u^2.
I radial_tail(I x,int n) {
    if (x.lo == 0) return polynomial[n][0];
    I s=0;
    for (int d=0;d<=n;++d) {
        I y=std::max(x.lo,2.0*d);
        s=s+I(std::abs(polynomial[n][d]))*power(y,d)*decay(positive(y/2));
    }
    return I(std::min(s.hi,double(polynomial[n][0])));
}

I absolute_per_u(const std::vector<Bounds>& info,double u) {
    I s=0;
    for (std::size_t i=0;i<terms.size();++i)
        s=s+info[i].abs_w*radial_tail(positive(info[i].lo_v*I(u)*I(u)),terms[i].n);
    return s;
}

double small_theta() {
    // Lower t bound is zero. Divide the residual kernel's t^3 out
    // analytically rather than dividing interval endpoints by t^3.
    I size=0;
    I t=theta_start;
    for (const Term& g:terms) {
        I r=2*g.pq/g.p2;
        size=size+2*I(abs_upper(g.w))*power(t,g.m+2)*power(r,g.n+1)*root(r)*polynomial[g.n][0];
    }
    I penalty=alpha-size;
    if (penalty.lo<=0) throw std::runtime_error("small theta coefficient");
    double u=(1/penalty).hi;
    // For a floor, explicitly minimize the piecewise linear h with slope zero.
    double floor=std::min(h_at(0).lo,h_at(u).lo);
    for (std::size_t j=0;j<knots.size()&&knots[j].lo<=u;++j)
        floor=std::min(floor,heights[j].lo);
    if (floor<power(t,3).hi) throw std::runtime_error("small theta h floor");
    return u;
}


// Taylor coefficients through order four about an arbitrary point in a box.
// The zeroth coefficient is an interval over all such expansion points.
using Jet=std::array<I,5>;
Jet multiply(const Jet& a,const Jet& b) {
    Jet out{};
    for (int n=0;n<=4;++n)
        for (int k=0;k<=n;++k) out[n]=out[n]+a[k]*b[n-k];
    return out;
}
Jet inverse(const Jet& a) {
    Jet out{1/a[0]};
    for (int n=1;n<=4;++n) {
        for (int k=1;k<=n;++k) out[n]=out[n]-a[k]*out[n-k];
        out[n]=out[n]*out[0];
    }
    return out;
}
Jet series_root(const Jet& a) {
    Jet out{root(a[0])};
    I d=2*out[0];
    for (int n=1;n<=4;++n) {
        I v=a[n];
        for (int k=1;k<n;++k) v=v-out[k]*out[n-k];
        out[n]=v/d;
    }
    return out;
}
Jet series_decay(const Jet& a) {
    Jet out{decay(positive(a[0]))};
    for (int n=1;n<=4;++n) {
        for (int k=1;k<=n;++k) out[n]=out[n]-k*a[k]*out[n-k];
        out[n]=out[n]/n;
    }
    return out;
}
Jet jet_power(I t,int exponent) {
    Jet out{};
    int binomial=1;
    for (int d=0;d<=std::min(exponent,4);++d) {
        out[d]=binomial*power(t,exponent-d);
        binomial=binomial*(exponent-d)/(d+1);
    }
    return out;
}
double theta_jet(I t,I u,const std::vector<Bounds>& info,I c,I k) {
    I t2=t*t, u2=positive(u*u);
    I result=-alpha*u-15*t2*c-35*t2*t*u*k;
    for (std::size_t i=0;i<terms.size();++i) {
        const auto& g=terms[i];
        const auto& z=info[i];
        Jet inv=inverse({g.p2+g.q2*t2,2*g.q2*t,g.q2});
        Jet r{};
        Jet x{};
        x[0]=positive(I(z.lo_v.lo,z.hi_v.hi)*u2);
        for (int j=0;j<=4;++j) {
            r[j]=2*g.pq*inv[j];
            if (j) x[j]=-g.p2*g.p2*inv[j]*u2;
        }
        Jet earg=x;
        for (I& value:earg) value=value/2;
        Jet poly{polynomial[g.n][g.n]};
        for (int j=g.n-1;j>=0;--j) {
            poly=multiply(poly,x);
            poly[0]=poly[0]+polynomial[g.n][j];
        }
        Jet prefactor=series_root(r);
        for (int j=0;j<=g.n;++j) prefactor=multiply(prefactor,r);
        Jet part=multiply(multiply(prefactor,jet_power(t,g.m+5)),
                          multiply(poly,series_decay(earg)));
        result=result+2*g.w*u*part[4];
    }
    return abs_upper(result);
}
double radial_jet(I u,const std::vector<Bounds>& info) {
    static const auto fourth=[] {
        std::array<std::array<int,20>,6> result{};
        for (int n=0;n<=5;++n) {
            auto& p=result[n];
            for (int d=0;d<=n;++d) p[2*d+1]=polynomial[n][d];
            for (int r=0;r<4;++r) {
                std::array<int,20> derived{};
                for (int d=0;d<18;++d) {
                    if (d>0) derived[d-1]+=d*p[d];
                    derived[d+1]-=p[d];
                }
                p=derived;
            }
        }
        return result;
    }();
    I result=0;
    for (std::size_t i=0;i<terms.size();++i) {
        const auto& z=info[i];
        int n=terms[i].n;
        I v(z.lo_v.lo,z.hi_v.hi);
        I x=positive(v*u*u);
        I polynomial_value=fourth[n][2*n+5];
        for (int j=2*n+3;j>=1;j-=2)
            polynomial_value=polynomial_value*x+fourth[n][j];
        result=result+z.signed_w*v*v*u*polynomial_value*decay(positive(x/2));
    }
    return (I(abs_upper(result))/24).hi;
}

std::pair<double,bool> check_box(const Box& b,const std::vector<Bounds>& info) {
    I t(b.tl,b.th), u(b.ul,b.uh);
    I tu=positive(t*u), t3=power(t,3), t6=power(t,6);
    auto [a,m]=lower_line(u);
    auto [c,k]=lower_line(tu);
    I base=t3*(1-alpha*u*(1+t))-(a+m*u)-t6*(c+k*tu);
    I direct=base;
    I u2=positive(u*u);
    for (std::size_t i=0;i<terms.size();++i) {
        const auto& z=info[i];
        I x=positive(I(z.lo_v.lo,z.hi_v.hi)*u2);
        direct=direct+z.signed_w*u*evaluate_poly(x,terms[i].n,false)*decay(positive(x/2));
    }
    if (direct.hi<=0) return {direct.hi,false};

    I error_t=alpha*b.uh+15*I(b.th)*I(b.th)*abs_upper(c)+35*power(b.th,3)*b.uh*abs_upper(k);
    I error_u=0;
    I t_radius=I(b.tl)/4;
    I ul=b.ul,uh=b.uh;
    for (std::size_t i=0;i<terms.size();++i) {
        const auto& z=info[i];
        int n=terms[i].n;
        I grow=I(25)/16*z.hi_v*uh*uh;
        I fade=I(7)/32*z.lo_v*ul*ul;
        error_t=error_t+z.t_cauchy*uh*evaluate_poly(grow,n,true)*decay(positive(fade))/power(t_radius,4);
        double ru=std::max((1/(2*root(z.hi_v))).lo,(ul/8).lo);
        I ur=ru;
        I square_min=ul*ul-2*ul*ur-ur*ur;
        I exponent=z.lo_v*square_min/2;
        I max_exp=2;
        if (square_min.lo>=0) max_exp=decay(positive(exponent));
        // For negative square_min, |exp| <= exp(v_max*ru^2)
        // and v_max*ru^2 <= 1/4 whenever ru is set by the width.
        // If set by u_low/8, square_min is positive.
        error_u=error_u+z.abs_w*(uh+ur)*evaluate_poly(z.hi_v*power(uh+ur,2),n,true)
                          *max_exp/power(ur,4);
    }
    I dt=I(b.th)-b.tl, du=I(b.uh)-b.ul;
    if (check_jets) {
        error_t=I(std::min(error_t.hi,theta_jet(t,u,info,c,k)));
        error_u=I(std::min(error_u.hi,radial_jet(u,info)));
    }
    I t_part=power(dt,4)*error_t, u_part=5*power(du,4)*error_u;
    I remainder=(t_part+u_part)/64;
    static const I invert[4][4]{
        {1,0,0,0},{-I(10)/9,I(8)/3,-I(8)/9,I(1)/3},
        {I(1)/3,-I(8)/9,I(8)/3,-I(10)/9},{0,0,0,1}
    };
    static constexpr double node[4]{0,0.25,0.75,1};
    I grid[4][4], us[4];
    for (int j=0;j<4;++j) us[j]=positive(I(b.ul)+node[j]*du);
    for (int i=0;i<4;++i) {
        I ts=I(b.tl)+node[i]*dt, ts2=ts*ts, ts3=power(ts,3), ts6=ts3*ts3;
        for (int j=0;j<4;++j) {
            I r=us[j];
            grid[i][j]=ts3*(1-alpha*r*(1+ts))-(a+m*r)-ts6*(c+k*ts*r);
        }
        for (const Term& g:terms) {
            I d=g.p2+g.q2*ts2;
            I v=g.p2*g.q2*ts2/d, r=2*g.pq/d;
            I w=2*g.w*power(ts,g.m+5)*power(r,g.n+1)*root(r);
            for (int j=0;j<4;++j) {
                I x=positive(v*us[j]*us[j]);
                grid[i][j]=grid[i][j]+w*us[j]*evaluate_poly(x,g.n,false)*decay(positive(x/2));
            }
        }
    }
    I controls[4][4];
    for (int i=0;i<4;++i) for (int j=0;j<4;++j)
        for (int k2=0;k2<4;++k2)
            controls[i][j]=controls[i][j]+invert[i][k2]*grid[k2][j];
    double highest=-INFINITY;
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) {
        I v=0;
        for (int k2=0;k2<4;++k2) v=v+invert[j][k2]*controls[i][k2];
        highest=std::max(highest,v.hi);
    }
    double theta_step=(b.th-b.tl)/b.tl;
    double radial_step=(b.uh-b.ul)/(.06+b.ul);
    bool split_theta=check_jets?
        (theta_step>4*radial_step||(radial_step<=4*theta_step&&t_part.hi>u_part.hi)):
        theta_step>radial_step;
    return {(I(highest)+remainder).hi,split_theta};
}

std::vector<Slab> make_slabs(double ratio) {
    std::vector<Slab> slabs;
    for (double tl=theta_start;tl<1;) {
        double th=std::min(1.0,tl*ratio);
        auto info=prepare(tl,th);
        double tail=2;
        I min_t3=power(tl,3);
        for (;;) {
            I penalty=alpha*(1+I(tl))-absolute_per_u(info,tail)/min_t3;
            if ((1-I(tail)*penalty).hi<=0 && penalty.lo>0) break;
            tail*=2;
            if (tail>65536) throw std::runtime_error("large u tail failed");
        }
        slabs.push_back({tl,th,tail});
        tl=th;
    }
    return slabs;
}

void verify_slab(Slab s) {
    try {
        std::vector<Box> pending{{s.tl,s.th,0,s.tail,0}};
        std::map<std::pair<double,double>,std::vector<Bounds>> cache;
        while (!pending.empty()&&!failed.load(std::memory_order_relaxed)) {
            Box b=pending.back();
            pending.pop_back();
            long long count=++total;
            if (count%20000==0) {
                std::lock_guard<std::mutex> guard(logs);
                std::cerr<<"boxes="<<count<<" theta="<<b.tl<<" u="<<b.ul<<'\n';
            }
            auto key=std::make_pair(b.tl,b.th);
            auto item=cache.find(key);
            if (item==cache.end()) item=cache.emplace(key,prepare(b.tl,b.th)).first;
            auto [bound,split_theta]=check_box(b,item->second);
            if (bound<=0) {
                ++leaves;
                int d=deepest.load();
                while (d<b.depth&&!deepest.compare_exchange_weak(d,b.depth)) {}
                if (cover.is_open()) {
                    std::lock_guard<std::mutex> guard(logs);
                    cover<<"box "<<b.tl<<' '<<b.th<<' '<<b.ul<<' '<<b.uh<<'\n';
                }
                continue;
            }
            if (b.depth>=MELLIN_MAX_DEPTH || count>=box_limit) {
                std::lock_guard<std::mutex> guard(logs);
                std::cerr<<std::setprecision(17)<<"unresolved theta=["<<b.tl<<','<<b.th
                         <<"] u=["<<b.ul<<','<<b.uh<<"] upper="<<bound<<'\n';
                throw std::runtime_error("continuum subdivision did not close");
            }
            if (split_theta) {
                double mid=(b.tl+b.th)*.5;
                pending.push_back({b.tl,mid,b.ul,b.uh,b.depth+1});
                pending.push_back({mid,b.th,b.ul,b.uh,b.depth+1});
            } else {
                double mid=(b.ul+b.uh)*.5;
                pending.push_back({b.tl,b.th,b.ul,mid,b.depth+1});
                pending.push_back({b.tl,b.th,mid,b.uh,b.depth+1});
            }
        }
    } catch (const std::exception& error) {
        failed=true;
        std::lock_guard<std::mutex> guard(logs);
        std::cerr<<error.what()<<'\n';
    }
}

int main(int argc,char** argv) {
    static_assert(std::numeric_limits<double>::is_iec559);
    try {
        if (argc>1 && std::string(argv[1])!="-") {
            cover.open(argv[1]);
            if (!cover) throw std::runtime_error("cannot open cover");
            cover<<std::hexfloat;
        }
        if (argc>2) box_limit=std::stoll(argv[2]);
        check_jets=argc>4&&std::string(argv[4])=="jets";
        double ratio=argc>3?std::stod(argv[3]):1.25;
        if (!(ratio>=1.01&&ratio<=2)) throw std::runtime_error("scale slab ratio");
        Integer d,a;
        int k,b;
        auto read=[]() {
            Integer v;
            if (!(std::cin>>v)||std::abs(static_cast<double>(v))>9000000000000000.0)
                throw std::runtime_error("invalid exact integer");
            return v;
        };
        d=read(); a=read(); k=read(); b=read();
        if (d<=0||d>1000000000||a<=0||k<2||b<1) throw std::runtime_error("header");
        auto r=[d](Integer x){return x==0?I(0):I(x)/I(d);};
        alpha=r(a);
        Integer last=-1;
        for (int j=0;j<k;++j) {
            Integer x=read();
            if ((j==0&&x!=0)||x<=last) throw std::runtime_error("non-increasing knots");
            knots.push_back(r(x));
            if (j>0 && knots[j].lo<=knots[j-1].hi) throw std::runtime_error("overlapping knot enclosures");
            last=x;
        }
        for (int j=0;j<k;++j) {
            Integer x=read();
            if (x<0||(j==k-1&&x!=0)) throw std::runtime_error("invalid h");
            heights.push_back(r(x));
        }
        std::map<std::tuple<Integer,Integer,int,int>,I> weights;
        for (int block=0;block<b;++block) {
            int n=read(), rank=read();
            if (n<1||n>200||rank<0||rank>1000) throw std::runtime_error("Gram shape");
            std::vector<Integer> w(n);
            std::vector<int> m(n);
            for (auto& width:w) {
                width=read();
                if (width<=0) throw std::runtime_error("Gaussian width");
            }
            for (auto& order:m) {
                order=read();
                if (order<0||order>5||order%2!=m.front()%2) throw std::runtime_error("Gaussian parity");
            }
            for (int l=0;l<rank;++l) {
                std::vector<I> f(n);
                for (int j=0;j<n;++j) f[j]=r(read())*(I(normal[m[j]])/1000000);
                for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
                    if ((f[i].lo==0&&f[i].hi==0)||(f[j].lo==0&&f[j].hi==0)) continue;
                    auto key=std::make_tuple(w[i],w[j],m[i],(m[i]+m[j])/2);
                    weights[key]=weights[key]+f[i]*f[j]/3;
                }
            }
        }
        for (const auto& [key,w]:weights) {
            auto [p,q,m,n]=key;
            // Basis normalization contains p^(-m_i) q^(-m_j);
            // pulling out (p*q)^(-n) leaves (q/p)^(m_i-n).
            I adjust=m>=n?power(r(q)/r(p),m-n):power(r(p)/r(q),n-m);
            terms.push_back({r(p)*r(p),r(q)*r(q),r(p)*r(q),w*adjust,m,n});
        }
        double u=small_theta();
        auto slabs=make_slabs(ratio);
        if (cover.is_open()) {
            cover<<"small "<<theta_start<<' '<<u<<'\n';
            for (const Slab& s:slabs) cover<<"tail "<<s.tl<<' '<<s.th<<' '<<s.tail<<'\n';
        }
        std::reverse(slabs.begin(),slabs.end());
        std::cout<<"terms="<<terms.size()<<" theta slabs="<<slabs.size()<<std::endl;
        #pragma omp parallel for schedule(dynamic)
        for (std::size_t j=0;j<slabs.size();++j) verify_slab(slabs[j]);
        if (failed) return 1;
        std::cout<<"certified "<<slabs.size()<<" scale slabs, "<<total<<" interval boxes, "
                 <<leaves<<" accepted leaves, depth "<<deepest<<'\n';
        return 0;
    } catch (const std::exception& ex) {
        std::cerr<<ex.what()<<'\n';
        return 1;
    }
}

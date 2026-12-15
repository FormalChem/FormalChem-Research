#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Int = long long;

struct Interval {
    double low, high;
    Interval(double x = 0) : low(x), high(x) {}
    Interval(double a, double b) : low(a), high(b) {}
};

double down(double x) { return std::nextafter(x, -INFINITY); }
double up(double x) { return std::nextafter(x, INFINITY); }
Interval operator+(Interval a, Interval b) { return {down(a.low+b.low), up(a.high+b.high)}; }
Interval operator-(Interval a) { return {-a.high, -a.low}; }
Interval operator-(Interval a, Interval b) { return a + (-b); }
Interval operator*(Interval a, Interval b) {
    auto [lo, hi] = std::minmax({a.low*b.low, a.low*b.high, a.high*b.low, a.high*b.high});
    return {down(lo), up(hi)};
}
Interval operator/(Interval a, Interval b) {
    if (b.low <= 0 && b.high >= 0) throw std::runtime_error("interval division by zero");
    return a * Interval(down(1/b.high), up(1/b.low));
}
double magnitude(Interval a) { return std::max(std::abs(a.low), std::abs(a.high)); }
Interval ipow(Interval a, int n) {
    Interval result = 1;
    for (int i=0; i<n; ++i) result = result*a;
    return result;
}

const Interval half_pi(0x1.921fb54442d18p+0, 0x1.921fb54442d19p+0);

struct Trig { Interval sine, cosine; };

Trig sincos_enclosed(Interval argument) {
    long quadrant = std::lround(argument.low / half_pi.low);
    Interval x = argument - Interval(quadrant)*half_pi;
    if (magnitude(x) > 0.8) throw std::runtime_error("trigonometric reduction");
    Interval z = x*x;
    Interval sine = 1, cosine = 1;
    for (int k=8; k>=1; --k) {
        sine = 1-z*sine/Interval((2*k+1)*(2*k));
        cosine = 1-z*cosine/Interval((2*k)*(2*k-1));
    }
    // Taylor remainders at |x| <= 4/5, rounded up to 10^-16.
    Interval error(-1e-16, 1e-16);
    sine = x*sine+error;
    cosine = cosine+error;
    switch ((quadrant % 4 + 4) % 4) {
        case 0: return {sine, cosine};
        case 1: return {cosine, -sine};
        case 2: return {-sine, -cosine};
        default: return {-cosine, sine};
    }
}

struct Value { Interval value, radial, spectral; };

Value primitive(Interval s, Interval u) {
    Interval x = s*u;
    auto [sine, cosine] = sincos_enclosed(x);
    Interval val, du;
    if (magnitude(x) < 0.5) {
        Interval z = x*x;
        Interval p = 0, q = 0;
        Int factorial = 1;
        std::vector<Interval> p_coeff, q_coeff;
        for (int k=0; k<=8; ++k) {
            if (k != 0) factorial *= (2*k)*(2*k+1);
            Interval coeff = Interval(k % 2 ? -1 : 1) / Interval(factorial*(2*k+3));
            p_coeff.push_back(coeff);
            q_coeff.push_back(Interval(2*k+1)*coeff);
        }
        for (int k=8; k>=0; --k) {
            p = p*z+p_coeff[k];
            q = q*z+q_coeff[k];
        }
        Interval error(-1e-16, 1e-16);
        val = ipow(s,3)*u*(p+error);
        du = ipow(s,3)*(q+error);
    } else {
        val = (sine-x*cosine)/(u*u);
        du = (s*s*sine-2*val)/u;
    }
    return {val,du,s*sine};
}

struct Ratio { Int n,d; };
bool less_ratio(Ratio a, Ratio b) { return (__int128)a.n*b.d < (__int128)b.n*a.d; }
Interval from_ratio(Ratio a) { return Interval(a.n)/Interval(a.d); }

struct Frequency { int index; bool moving; };
struct Jump { Interval edge, weight; bool moving; };
struct Band { Frequency left, right; Interval coeff; };
struct Sector { double low, high; std::vector<Jump> jumps; std::vector<Band> bands; };
struct Box { double tl, th, ul, uh; int depth; };

std::vector<Int> edge_int, knot_int;
std::vector<Interval> edges, knots, values;
std::vector<std::vector<Interval>> coeff;
Interval alpha;
int n;
long long boxes=0;
int deepest=0;

Interval frequency(Frequency f, Interval t) { return f.moving ? t*edges[f.index] : edges[f.index]; }

Sector make_sector(Ratio lo, Ratio hi) {
    Sector sector{from_ratio(lo).low,from_ratio(hi).high,{},{}};
    Ratio middle{lo.n+hi.n,lo.d+hi.d};
    std::vector<Frequency> order;
    for (int j=0; j<=n; ++j) {
        order.push_back({j,false});
        order.push_back({j,true});
    }
    auto exact_frequency = [middle](Frequency f) {
        using Wide = __int128;
        return f.moving ? std::pair<Wide,Wide>{Wide(edge_int[f.index])*middle.n,middle.d} :
                          std::pair<Wide,Wide>{edge_int[f.index],1};
    };
    // Cross-products are exact even where an endpoint order changes.
    std::sort(order.begin(),order.end(),[&](Frequency a,Frequency b) {
        auto [an,ad]=exact_frequency(a);
        auto [bn,bd]=exact_frequency(b);
        return an*bd<bn*ad;
    });
    int fixed=-1,moving=-1;
    Interval previous=0;
    for (std::size_t j=0; j<order.size(); ++j) {
        Frequency f=order[j];
        (f.moving ? moving : fixed)=f.index;
        Interval next=0;
        if (fixed>=0 && fixed<n && moving>=0 && moving<n) {
            next=coeff[fixed][moving];
            sector.bands.push_back({f,order[j+1],next});
        }
        if (magnitude(next-previous)>1e-300) {
            sector.jumps.push_back({edges[f.index],previous-next,f.moving});
        }
        previous=next;
    }
    return sector;
}

Interval h_at(Interval x, int segment) {
    if (segment >= static_cast<int>(knots.size())-1) return 0;
    Interval slope = (values[segment+1]-values[segment])/(knots[segment+1]-knots[segment]);
    return values[segment]+slope*(x-knots[segment]);
}

int segment_at(double x) {
    auto it=std::upper_bound(knots.begin(),knots.end(),x,[](double y, Interval v) {return y<v.low;});
    return std::max(0,int(it-knots.begin())-1);
}

std::pair<Interval,Interval> lower_line(Interval domain, double center) {
    int j=segment_at(center);
    Interval slope=0;
    if (j+1<static_cast<int>(knots.size())) {
        slope=(values[j+1]-values[j])/(knots[j+1]-knots[j]);
    }
    double m=slope.low;
    // The minimum of h(x)-m*x is attained at an endpoint or an enclosed knot.
    double c=INFINITY;
    for (int k=0; k<static_cast<int>(knots.size()); ++k) {
        if (knots[k].high>=domain.low && knots[k].low<=domain.high) {
            c=std::min(c,(values[k]-Interval(m)*knots[k]).low);
        }
    }
    for (double x : {domain.low,domain.high}) {
        int k=segment_at(x);
        for (int neighbor=std::max(0,k-1); neighbor<=std::min(int(knots.size())-1,k+1); ++neighbor) {
            if (x>=knots[neighbor].low &&
                (neighbor+1==static_cast<int>(knots.size()) || x<=knots[neighbor+1].high)) {
                c=std::min(c,(h_at(Interval(x),neighbor)-Interval(m)*Interval(x)).low);
            }
        }
        // Very small negative lower end from outward arithmetic at x=0.
        if (x < 0) c=std::min(c,(h_at(Interval(x),0)-Interval(m)*Interval(x)).low);
    }
    if (!std::isfinite(c)) throw std::runtime_error("majorant interval");
    return {Interval(c),Interval(m)};
}

double upper_residual(const Sector& sector,const Box& b) {
    Interval tr(b.tl,b.th), ur(b.ul,b.uh);
    Interval t((b.tl+b.th)/2), u((b.ul+b.uh)/2);
    auto [c1,m1]=lower_line(ur,u.low);
    auto [c2,m2]=lower_line(tr*ur,(t*u).low);
    Interval j=0,jt=0,ju=0;
    Interval jt_bound=0,jtt_bound=0,jtu_bound=0,j_bound=0,ju_bound=0,juu_bound=0;
    for (const auto& jump : sector.jumps) {
        Interval edge=jump.edge, w=jump.weight;
        Interval s=jump.moving ? t*edge : edge;
        Value p=primitive(s,u);
        j=j+w*p.value;
        ju=ju+w*p.radial;
        if (jump.moving) {
            jt=jt+w*edge*p.spectral;
            Interval sh=(tr*edge).high;
            Interval absw=magnitude(w);
            jt_bound=jt_bound+absw*edge*sh;
            jtt_bound=jtt_bound+absw*edge*edge*(1+sh*Interval(b.uh));
            jtu_bound=jtu_bound+absw*edge*sh*sh;
        }
    }
    for (const auto& band : sector.bands) {
        Interval left=frequency(band.left,tr),right=frequency(band.right,tr);
        Interval l=std::max(0.0,std::min(left.low,right.low)), h=std::max(left.high,right.high);
        Interval absw=magnitude(band.coeff);
        j_bound=j_bound+absw*(ipow(h,2)-ipow(l,2))/2;
        ju_bound=ju_bound+absw*(ipow(h,3)-ipow(l,3))/3;
        juu_bound=juu_bound+absw*(ipow(h,4)-ipow(l,4))/4;
    }
    Interval residual=ipow(t,3)*(1-alpha*u*(1+t))+2*t*t*j-(c1+m1*u)-ipow(t,6)*(c2+m2*t*u);
    Interval dt=3*t*t-alpha*u*(3*t*t+4*ipow(t,3))+4*t*j+2*t*t*jt
                -6*ipow(t,5)*c2-7*ipow(t,6)*m2*u;
    Interval du=-alpha*(ipow(t,3)+ipow(t,4))+2*t*t*ju-m1-ipow(t,7)*m2;
    if (residual.low>0) {
        // The affine majorants can be below h at the midpoint, so use this only as diagnostics.
        int h1=segment_at(u.low),h2=segment_at((t*u).low);
        auto actual=ipow(t,3)*(1-alpha*u*(1+t))+2*t*t*j-h_at(u,h1)-ipow(t,6)*h_at(t*u,h2);
        if (actual.low>1e-10) {
            std::cerr << "Infeasible midpoint theta=" << t.low << " u=" << u.low
                      << " residual >= " << actual.low << '\n';
            throw std::runtime_error("candidate violates a continuum constraint");
        }
    }
    Interval T=b.th,U=b.uh;
    Interval dtt=6*T+alpha*U*(6*T+12*T*T)+4*j_bound+8*T*jt_bound+2*T*T*jtt_bound+
                 30*ipow(T,4)*Interval(magnitude(c2))+42*ipow(T,5)*U*Interval(magnitude(m2));
    Interval dtu=alpha*(3*T*T+4*ipow(T,3))+4*T*ju_bound+2*T*T*jtu_bound+
                 7*ipow(T,6)*Interval(magnitude(m2));
    Interval duu=2*T*T*juu_bound;
    Interval et=std::max((t-Interval(b.tl)).high,(Interval(b.th)-t).high);
    Interval eu=std::max((u-Interval(b.ul)).high,(Interval(b.uh)-u).high);
    return (residual+Interval(magnitude(dt))*et+Interval(magnitude(du))*eu
            +dtt*et*et/2+dtu*et*eu+duu*eu*eu/2).high;
}

void verify_sector(const Sector& sector) {
    // Divide by theta^3, use the absolute endpoint primitive bound, and
    // exploit that the upper bound decreases monotonically with u.
    Interval w0=0,w1=0;
    Interval tr(sector.low,sector.high);
    for (const auto& jump : sector.jumps) {
        Interval weight=magnitude(jump.weight);
        w0=w0+weight;
        w1=w1+weight*(jump.moving ? tr*jump.edge : jump.edge);
    }
    double tail=1;
    while ((1-alpha*Interval(tail)*(1+Interval(sector.low))
            +2*(w1/Interval(tail)+w0/Interval(tail*tail))/Interval(sector.low)).high>0) {
        tail*=2;
    }
    std::vector<Box> pending{{sector.low,sector.high,0,tail,0}};
    while (!pending.empty()) {
        Box b=pending.back();
        pending.pop_back();
        ++boxes;
        deepest=std::max(deepest,b.depth);
        if (upper_residual(sector,b)<=0) continue;
        if (b.depth>=58) {
            std::cerr<<std::setprecision(17)<<"unresolved theta=["<<b.tl<<','<<b.th
                     <<"] u=["<<b.ul<<','<<b.uh<<"] after "<<boxes<<" boxes\n";
            throw std::runtime_error("proof did not close at depth 58");
        }
        if (b.th-b.tl>(b.uh-b.ul)/3) {
            double mid=(b.tl+b.th)/2;
            pending.push_back({b.tl,mid,b.ul,b.uh,b.depth+1});
            pending.push_back({mid,b.th,b.ul,b.uh,b.depth+1});
        } else {
            double mid=(b.ul+b.uh)/2;
            pending.push_back({b.tl,b.th,b.ul,mid,b.depth+1});
            pending.push_back({b.tl,b.th,mid,b.uh,b.depth+1});
        }
    }
}

#include "verify_gaussian.inc"

int main() {
    static_assert(std::numeric_limits<double>::is_iec559);
    try {
        Int den,alpha_int;
        int k,rank;
        if (!(std::cin>>den>>n>>k>>rank>>alpha_int) || den<=0 || den>1000000000 ||
            n==0 || n<-1000 || n>1000 || k<2 || rank<0 || alpha_int<=0)
            throw std::runtime_error("invalid header");
        bool gaussian=n<0;
        n=std::abs(n);
        auto rational=[den](Int x) {
            if (x < -9000000000000000LL || x > 9000000000000000LL)
                throw std::runtime_error("integer exceeds exact double range");
            return Interval(x)/Interval(den);
        };
        alpha=rational(alpha_int);
        Int x;
        for (int j=0;j<=n;++j) {
            std::cin>>x;
            if (x<=0 || x>100000000000LL || (!edge_int.empty() && x<=edge_int.back()))
                throw std::runtime_error("invalid frequency edges");
            edge_int.push_back(x);
            edges.push_back(rational(x));
        }
        std::vector<Interval> norm;
        for (int j=0;j<n;++j) {std::cin>>x; norm.push_back(rational(x));}
        for (int j=0;j<k;++j) {
            std::cin>>x;
            if ((j==0 && x!=0) || (j>0 && x<=knot_int.back())) throw std::runtime_error("invalid knots");
            knot_int.push_back(x);
            knots.push_back(x==0 ? Interval(0) : rational(x));
        }
        for (int j=0;j<k;++j) {
            std::cin>>x;
            if (x<0 || (j==k-1 && x!=0)) throw std::runtime_error("invalid h values");
            values.push_back(x==0 ? Interval(0) : rational(x));
        }
        coeff.assign(n,std::vector<Interval>(n,0));
        for (int l=0;l<rank;++l) {
            std::vector<Interval> row;
            for (int j=0;j<n;++j) {std::cin>>x;row.push_back(gaussian ? rational(x) : rational(x)*norm[j]);}
            for (int i=0;i<n;++i) for (int j=0;j<n;++j)
                coeff[i][j]=coeff[i][j]+row[i]*row[j];
        }
        if (!std::cin) throw std::runtime_error("incomplete certificate");
        if (gaussian) {
            verify_gaussian(norm);
            return 0;
        }
        std::vector<Ratio> breaks{{1,1}};
        for (int i=0;i<n;++i) for(int j=i+1;j<=n;++j) breaks.push_back({edge_int[i],edge_int[j]});
        std::sort(breaks.begin(),breaks.end(),less_ratio);
        breaks.erase(std::unique(breaks.begin(),breaks.end(),[](Ratio a,Ratio b) {
            return !less_ratio(a,b)&&!less_ratio(b,a);
        }),breaks.end());
        // For theta < e_0/e_n there is no spectral overlap. When u >=
        // 1/alpha the residual is nonpositive. Below it, h >= (e_0/e_n)^3.
        Interval low_theta=from_ratio(breaks.front());
        double h_floor=ipow(low_theta,3).high;
        double bound_u=(1/alpha).high;
        double floor_limit=INFINITY;
        for (int j=0;j<k && knots[j].low<=bound_u;++j) floor_limit=std::min(floor_limit,values[j].low);
        int k_end=segment_at(bound_u);
        for (int j=std::max(0,k_end-1);j<=std::min(k-1,k_end+1);++j)
            if (bound_u>=knots[j].low && (j==k-1 || bound_u<=knots[j+1].high))
                floor_limit=std::min(floor_limit,h_at(Interval(bound_u),j).low);
        if (!(floor_limit>=h_floor)) throw std::runtime_error("small-theta tail requires more h");
        for (std::size_t j=1;j<breaks.size();++j) {
            verify_sector(make_sector(breaks[j-1],breaks[j]));
        }
        std::cout<<"certified "<<breaks.size()-1<<" spectral sectors, "<<boxes
                 <<" interval boxes, maximum subdivision depth "<<deepest<<'\n';
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}

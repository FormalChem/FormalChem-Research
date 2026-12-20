/*
  Directed binary64 verification on x86-64/SSE2. All real arithmetic used
  in bounds goes through Interval. Subdivision choices need only lie strictly
  between the shared endpoints. Standalone extension of Stage 4 verify_extended.cpp.
  The directed complex Gram product, contact orientations, orders up to 6,
  mixed E/Y norm enclosure, pure E tail and objective are checked here.
  Protocol and exact rational cost replay in certify_laguerre.py.
*/
#if defined(__FAST_MATH__) || !defined(__x86_64__)
#error "requires strict floating point and x86-64 SSE2"
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#include <xmmintrin.h>
using std::vector;
void need(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
inline double add(double x,double y){asm volatile("addsd %1,%0":"+x"(x):"x"(y));return x;}
inline double mul(double x,double y){asm volatile("mulsd %1,%0":"+x"(x):"x"(y));return x;}
inline double divu(double x,double y){asm volatile("divsd %1,%0":"+x"(x):"x"(y));return x;}
inline double sqrtr(double x){asm volatile("sqrtsd %1,%0":"=x"(x):"x"(x));return x;}
struct Interval{
    double lo,hi;
    Interval(double x=0):lo(x),hi(x){}
    Interval(double a,double b):lo(a),hi(b){}
};
using I=Interval;
I operator+(I x,I y){return {-add(-x.lo,-y.lo),add(x.hi,y.hi)};}
I operator-(I x){return {-x.hi,-x.lo};}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
    if(x.lo>=0){
        if(y.lo>=0)return {-mul(-x.lo,y.lo),mul(x.hi,y.hi)};
        if(y.hi<=0)return {-mul(-x.hi,y.lo),mul(x.lo,y.hi)};
        return {-mul(-x.hi,y.lo),mul(x.hi,y.hi)};
    }
    if(x.hi<=0)return -((-x)*y);
    if(y.lo>=0)return {-mul(-x.lo,y.hi),mul(x.hi,y.hi)};
    if(y.hi<=0)return -(x*(-y));
    return {-std::max(mul(-x.lo,y.hi),mul(-x.hi,y.lo)),std::max(mul(x.lo,y.lo),mul(x.hi,y.hi))};
}
I operator/(I x,I y){
    need(y.lo>0||y.hi<0,"zero denominator");
    return x*I(-divu(-1,y.hi),divu(1,y.lo));
}
I square(I x){
    if(x.lo>=0||x.hi<=0)return x*x;
    return {0,std::max(mul(x.lo,x.lo),mul(x.hi,x.hi))};
}
double mag(I x){return std::max(-x.lo,x.hi);}
I power(I x,int n){I y=1;while(n){if(n&1)y=y*x;n/=2;if(n)x=square(x);}return y;}
I root(I x){
    need(x.lo>=0,"invalid sqrt");
    return {x.lo==0?0:std::nextafter(sqrtr(x.lo),0.),sqrtr(x.hi)};
}
void rounding(){
    if(std::fesetround(FE_UPWARD)!=0 || (_mm_getcsr()&0x8040)!=0)throw std::runtime_error("rounding mode / FTZ / DAZ");
    volatile double a=1,b=0x1p-54;
    need(add(a,b)>1,"upward arithmetic");
    std::fesetround(FE_DOWNWARD);
    need(add(a,b)==1,"downward arithmetic");
    need(std::fesetround(FE_UPWARD)==0,"restore upward");
}
const I PI(0x1.921fb54442d18p+1,0x1.921fb54442d19p+1); // exact Machin enclosure verified in driver
I exp_small(I x){
    // |x|<=1/32, alternating partial sum through degree 8. Error <= (1/32)^9/9! < 2^-63.
    I a=1;
    for(int j=8;j>=1;--j)a=1-x*a/I(j);
    return a+I(-0x1p-63,0x1p-63);
}
I exp_pt(double x){
    need(x>=0&&std::isfinite(x),"exp domain");
    if(x>=746)return {0,0x1p-1074}; // 746 > 1074 log(2), also checked at startup
    // Important for the z^12 factor. Use floor(23 floor(x) / 16)
    // binary exponents; 23 log 2 < 16 is checked at startup.
    if(x>=64)return {0,std::ldexp(1.,-std::min(1074,int(x)*23/16))};
    static const auto table=[]{
        vector<I> v(64*32+1);
        I base=exp_small(I(1)/32);
        v[0]=1;
        for(size_t j=1;j<v.size();++j)v[j]=power(base,int(j));
        return v;
    }();
    // Split the remainder once more at 1/4096. Multiplying by 4096
    // is exact, and subtraction of floor(4096*x)/4096 is exact by
    // Sterbenz' lemma (or subtraction of zero). The degree-four
    // alternating remainder is <= 2^-60/5! < 2^-66.
    static const auto fine=[]{
        std::array<I,128> tab;
        for(int i=0;i<128;++i)tab[i]=exp_small(double(i)/4096);
        return tab;
    }();
    int j=int(x*4096);
    I r=x-double(j)/4096;
    I s=1-r*(1-r*(1-r*(1-r/4)/3)/2);
    return table[j/128]*fine[j%128]*(s+I(-0x1p-66,0x1p-66));
}
I decay(I x){
    I v=exp_pt(x.lo);
    if(x.lo==x.hi)return v;
    I width=I(x.hi)-x.lo;
    if(width.hi<.125)return {(v*(1-width)).lo,v.hi}; // exp(-d)>=1-d
    return {exp_pt(x.hi).lo,v.hi};
}
I log_unit(double m){
    I z=(I(m)-1)/(I(m)+1), z2=square(z),s=0,term=z;
    for(int j=1;j<44;j+=2){s=s+term/I(j);term=term*z2;}
    return 2*(s+I(0,(term/(45*(1-z2))).hi));
}
I log_pt(double x){
    need(x>0,"log domain");int k;
    double m=std::frexp(x,&k)*2;
    static const I ln2=log_unit(2);
    return log_unit(m)+(k-1)*ln2;
}
I cos_pt(I x){
    // Integer choice is arbitrary; |r|<=4 is checked, and the reduction uses interval pi.
    int k=int(std::nearbyint(x.lo/(2*PI.lo)));
    I r=x-(2*k)*PI;
    if(mag(r)>4){k+=r.lo>0?1:-1;r=x-(2*k)*PI;}
    need(mag(r)<=4,"cos reduction");
    I z=square(r),s=1;
    for(int j=40;j>=2;j-=2)s=1-z*s/I(j*(j-1));
    // 4^41/41! < 2^-80.
    s=s+I(-0x1p-80,0x1p-80);
    return {std::max(-1.,s.lo),std::min(1.,s.hi)};
}
struct Entry{int j,k;I real,imag;};
struct Block{
    char kind,mode;
    I param;
    int n;
    vector<I> re,im,M; // M is an absolute envelope, signed for constant real blocks
    vector<Entry> upper;
    void index(){
        for(int j=0;j<n;++j)for(int k=j;k<n;++k){
            int a=j*n+k,b=k*n+j;
            need(M[a].lo==M[b].lo&&M[a].hi==M[b].hi,"Hermitian Gram envelope symmetry");
            if(mag(re[a])>0||mag(im[a])>0)upper.push_back({a,b,re[a],im[a]});
        }
    }
};
vector<I> p,ys,kn,hv;
vector<Block> blocks;
I alpha;
long long integer(){long long v;need(bool(std::cin>>v)&&v>-(1LL<<53)&&v<(1LL<<53),"input integer");return v;}
I rat(){auto n=integer(),d=integer();need(d>0,"denominator");return I(double(n))/double(d);}

// Factor contacts and hats are dyadic. Compute a second rational cost bound
// in units of 2^-52, rounding positive products up by integer division.
// The exact (unrounded) contact and objective are also required by the driver.
using Wide=unsigned __int128;
Wide ceil_div(Wide a,Wide b){return a/b+(a%b!=0);}
Wide fixed(I x,int bits){
    need(x.lo==x.hi && mag(x)<=1024,"objective input");
    double v=std::ldexp(mag(x),bits);
    need(v==std::floor(v),"fixed point grid");
    return uint64_t(v);
}
Wide contact=0;
int stride;
I mixed_loss;
constexpr int DEG=12;
double L[DEG+1][DEG+1];
void init_laguerre(){
    // [z^k] n! L_n^(1/2) = (-1)^k binom(n,k) product_{j=k+1}^n (j+1/2).
    // Compute the integer before the exact power-of-two scaling.
    for(int n=0;n<=DEG;++n){
        Wide choose=1;
        for(int k=0;k<=n;++k){
            Wide num=choose;
            for(int j=k+1;j<=n;++j)num*=2*j+1;
            need(num<(Wide(1)<<53),"Laguerre integer range");
            double c=std::ldexp(double(uint64_t(num)),k-n);
            L[n][k]=(k%2)?-c:c;
            choose=choose*(n-k)/(k+1);
        }
    }
}
void cost(){
    const Wide unit=Wide(1)<<52;
    Wide value=fixed(alpha,52)+ceil_div(contact,Wide(1)<<26);
    // Each fixed-point factor has magnitude <=1024. Partial products fit
    // in 128 bits (the second stage below uses at most 126 bits).
    // Each h*length*length is computed in stages, first in units of 2^-60.
    need(kn.back().hi<=1024,"hat extent");
    Wide hats=0;
    for(size_t i=1;i<kn.size();++i){
        Wide a=fixed(kn[i-1],35),b=fixed(kn[i],35);
        Wide x=fixed(hv[i-1],48),y=fixed(hv[i],48);
        Wide r=ceil_div(x*(2*a+b)+y*(a+2*b),Wide(1)<<23);
        hats+=ceil_div((b-a)*r,Wide(1)<<35); // 6 integral u h, units 2^-60
    }
    need(hats<(Wide(1)<<64),"hat cost range");
    need((PI*1.e15).hi<=3141592653589795.,"rational pi upper");
    value+=ceil_div(4*Wide(3141592653589795LL)*hats,Wide(6000000000000000LL)*256);
    auto claim=integer();
    need(claim>0 && value<(Wide(1)<<86) && value*1000000000000ULL<=unit*claim,"rational objective ceiling");
    std::cout<<"rational cost PASS contact and hats, C <= "<<claim<<"/1000000000000\n";
}
I pi32(I x);
void read(){
    auto np=integer(),ny=integer(),nk=integer(),nb=integer(),m=integer();
    need(np>0&&ny>=0&&nk>1&&nb>0&&np<100&&ny<100&&nk<=12000&&nb<=200&&m>=0&&m<=6,"shape");
    stride=int(m)+1;
    alpha=rat();
    for(auto [v,n]:{std::pair<vector<I>*,long long>{&p,np},{&ys,ny},{&kn,nk},{&hv,nk}})
        for(int i=0;i<n;++i)v->push_back(rat());
    for(I x:p)need(x.lo>0 && x.hi<=1e6,"p");
    for(I x:ys)need(x.lo>0 && x.hi<=1e6,"a");
    for(int i=0;i<nk;++i)need(kn[i].lo==kn[i].hi&&hv[i].lo>=0&&hv[i].hi<=8&&(!i||kn[i].lo>kn[i-1].hi),"knots/values");
    need(kn.front().lo==0&&hv.back().hi==0&&alpha.lo>0,"support");
    for(int i=0;i<nb;++i){
        char kind;std::string mode;
        need(bool(std::cin>>kind>>mode)&&(kind=='E'||((kind=='Y'||kind=='M')&&ny>0)),"block");
        need(mode=="base"||mode=="cos"||mode=="gau","modulation");
        auto rank=integer();I param=rat();
        need(rank>0&&rank<500&&((mode=="base"&&mag(param)==0)||
             (mode!="base"&&param.lo>0&&param.hi<=30)),"rank/parameter");
        int ne=kind=='Y'?0:stride*np, n=1+ne+(kind=='E'?0:ny);
        vector<I> re(n*n),im(n*n);
        for(int r=0;r<rank;++r){
            vector<I> x(n),y(n);
            for(I& v:x)v=rat();
            for(I& v:y)v=rat();
            for(I v:{x[0],y[0]}){
                Wide q=fixed(v,39);
                contact+=q*q;
            }
            for(int j=0;j<n;++j)for(int k=0;k<n;++k){
                re[j*n+k]=re[j*n+k]+x[j]*x[k]+y[j]*y[k];
                // Accumulate conjugate entries in matching product order so
                // outward rounding preserves the same envelope on both sides.
                if(j<=k)im[j*n+k]=im[j*n+k]+x[j]*y[k]-y[j]*x[k];
                else im[j*n+k]=im[j*n+k]-y[j]*x[k]+x[j]*y[k];
            }
        }
        for(char family:{'E','Y'})if(kind==family||kind=='M'){
            int d=1+(family=='E'?ne:ny);
            Block b{family,mode[0],param,d,{},{},{}};
            auto index=[&](int j){return j==0||family=='E'?j:j+ne;};
            for(int j=0;j<d;++j)for(int k=0;k<d;++k){
                int id=index(j)*n+index(k);
                b.re.push_back(re[id]);b.im.push_back(im[id]);
                b.M.push_back(mode=="cos"?I(mag(re[id]))+mag(im[id]):re[id]);
            }
            b.index();
            blocks.push_back(std::move(b));
        }
        if(kind=='M'){
            // Mixed inverse Fourier product, measured in units of alpha.
            // Y_{a*t}(k) <= (a*t/k)^2, Y_a(k)<=1. Absolute radial integrals
            // of E_{p,m} and E_{p,m}/k^2 are (p/pi)^1.5 L[m][0] and
            // (p/pi)^1.5 L[m][0]/(4p(m+1/2)). At scale t the former gains
            // t^3. After division by t(1+t), t and t^2 are at most 1.
            for(int j=1;j<=ne;++j)for(int k=1;k<=ny;++k){
                int id=j*n+ne+k,order=(j-1)%stride;
                I P=p[(j-1)/stride], A=ys[k-1];
                mixed_loss=mixed_loss+2*(I(mag(re[id]))+mag(im[id]))*pi32(P)*L[order][0]
                                      *(1+square(A)/(4*P*(order+.5)));
            }
        }
    }
    cost();
    std::string extra;need(!(std::cin>>extra),"trailing input");
    alpha=alpha-mixed_loss;
    need(alpha.lo>0,"mixed Fourier norm");
    std::cout<<"mixed alpha charge <= "<<mixed_loss.hi<<'\n';
}
I hpoint(double u){
    if(u>=kn.back().hi)return 0;
    int j=int(std::upper_bound(kn.begin(),kn.end(),u,[](double u,I x){return u<x.lo;})-kn.begin())-1;
    need(j>=0,"h domain");I q=(I(u)-kn[j])/(kn[j+1]-kn[j]);
    return hv[j]+q*(hv[j+1]-hv[j]);
}
double hmin(I x){
    double v=std::min(hpoint(x.lo).lo,hpoint(x.hi).lo);
    auto it=std::upper_bound(kn.begin(),kn.end(),x.lo,[](double u,I k){return u<k.lo;});
    for(;it!=kn.end()&&it->lo<x.hi;++it)v=std::min(v,hv[it-kn.begin()].lo);
    return std::max(0.,v);
}
I pi32(I x){I r=x/PI;return r*root(r);}
I mod_at(const Block& b,I logt){
    if(b.mode=='b')return 1;
    if(b.mode=='g')return decay(b.param*square(logt));
    return cos_pt(b.param*logt);
}
struct Gaussian{I rate;std::array<I,DEG+1> c;int degree;};
struct Nearby{I rate,delta,c;};
struct Radial{
    I t,t2;
    vector<Gaussian> g;
    vector<I> yr,yc;
    vector<Nearby> near;
    Radial(I t):t(t),t2(square(t)){
        I logt(log_pt(t.lo).lo,log_pt(t.hi).hi);
        int n=p.size(),m=ys.size(),ne=stride*n+1,ny=m+1;
        vector<I> E(ne*ne),Y(ny*ny);
        for(const Block& b:blocks){
            I phi=mod_at(b,logt);
            // Re[t^(i omega) conj(v_j) v_k]. Gaussian frequency mixtures
            // are even, so their imaginary part integrates to zero.
            I sine=b.mode=='c'?cos_pt(PI/2-b.param*logt):I(0);
            auto& Q=b.kind=='E'?E:Y;
            // H_kj=conj(H_jk) by construction. Use the upper triangle
            // for both orientations. Skip only proven exact zeros.
            for(const auto& e:b.upper){
                I a=phi*e.real, d=sine*e.imag;
                Q[e.j]=Q[e.j]+a-d;
                if(e.j!=e.k)Q[e.k]=Q[e.k]+a+d;
            }
        }
        for(int i=0;i<n;++i){
            for(int side=0;side<2;++side){
                std::array<I,DEG+1> c{};
                for(int k=0;k<stride;++k){
                    int idx=1+i*stride+k;
                    I coeff=E[side?idx:ne*idx];
                    for(int l=0;l<=k;++l)c[l]=c[l]+L[k][l]*coeff;
                }
                I rate=side?p[i]*t2:p[i];
                I pref=pi32(rate);for(int k=0;k<stride;++k)c[k]=c[k]*pref;
                g.push_back({rate,c,stride-1});
            }
            for(int j=0;j<n;++j){
                I qt=p[j]*t2,d=p[i]+qt,s=p[i]*qt/d;
                I a=qt/d,b=p[i]/d;
                std::array<I,DEG+1> v{},poly{};
                std::array<I,DEG/2+1> ap{},bp{};
                ap[0]=bp[0]=1;
                for(int k=1;k<stride;++k){ap[k]=ap[k-1]*a;bp[k]=bp[k-1]*b;}
                for(int k=0;k<stride;++k)for(int l=0;l<stride;++l)
                    v[k+l]=v[k+l]+E[(1+i*stride+k)*ne+1+j*stride+l]*ap[k]*bp[l];
                int degree=2*(stride-1);
                for(int k=0;k<=degree;++k)for(int l=0;l<=k;++l)poly[l]=poly[l]+v[k]*L[k][l];
                I pref=pi32(s);for(I& x:poly)x=x*pref;
                g.push_back({s,poly,degree});
            }
        }
        for(I a:ys)yr.push_back(a);
        for(I b:ys)yr.push_back(b*t);
        yc.resize(2*m);
        for(int i=0;i<m;++i){
            I a=ys[i];I v=Y[1+i]*square(a)/(4*PI);
            yc[i]=yc[i]+Y[(1+i)*ny]*square(a)/(4*PI);yc[m+i]=yc[m+i]+v*t2;
            for(int j=0;j<m;++j){
                I bt=yr[m+j],diff=bt-a;
                I w=Y[(1+i)*ny+1+j]*square(a*bt)/(4*PI*(a+bt));
                if(diff.lo>mag(a)*.025||diff.hi< -mag(a)*.025){
                    I f=w/diff;yc[i]=yc[i]+f;yc[m+j]=yc[m+j]-f;
                }else{
                    I low(std::min(a.lo,bt.lo),std::min(a.hi,bt.hi));
                    I gap(diff.lo<=0&&diff.hi>=0?0:std::min(std::abs(diff.lo),std::abs(diff.hi)),mag(diff));
                    near.push_back({low,gap,w});
                }
            }
        }
    }
    I eval(I u)const{
        I u2=square(u),A=0,B=0;
        for(const auto& term:g){
            I z=term.rate*u2, f=term.c[term.degree];
            for(int j=term.degree-1;j>=0;--j)f=term.c[j]+z*f;
            A=A+f*decay(z);
        }
        for(size_t j=0;j<yr.size();++j)B=B+yc[j]*decay(yr[j]*u);
        for(auto x:near){
            I d=x.delta*u,phi;
            if(d.hi<.03){
                I s=1;
                for(int j=9;j>=2;--j)s=1-d*s/I(j);
                // phi(z)=integral_0^1 exp(-z v)dv. Through degree 8.
                phi=s+I(-0x1p-62,0x1p-62);
            }else if(d.lo>0)phi=(1-decay(d))/d;
            else phi=I(decay(d).lo,1);
            B=B+x.c*u*decay(x.rate*u)*phi;
        }
        return t2*(t*(1-alpha*(1+t)*u)+2*(u*A+B));
    }
};
I lag_abs(int n,I x){
    I v=std::abs(L[n][n]);
    for(int j=n-1;j>=0;--j)v=v*x+std::abs(L[n][j]);
    return v;
}
I poly_bound(int n){
    I v=0;
    for(int j=0;j<=n;++j)v=v+std::abs(L[n][j])*power(I(2*j),j)*decay(j);
    return v;
}
// On |z-t|<=tl/2, |arg z|<=pi/6, hence |arg s(z)|<=pi/3,
// |s/p|<=1, |s/(q z^2)|<=1 and |s|<=min(p,q|z|^2), since Re(z^2)>=0.
// For the real-t radial disc either |arg w|<=pi/6 or |Im w|<=r0;
// Re(w^2)>=|w|^2/2-2*r0^2 in the latter case.
// x^j exp(-x/2)<=(2j)^j exp(-j), and exp(2*pmax*r0^2), exp(amax*r0) <=3.
// For the Y pair use the holomorphic divided difference
// u * integral_0^1 exp(-u ((1-v)a + v b t)) dv, including a=b t.
// In the t disc |a+b t|>=a. For the real-t radial disc every rate
// is <= amax. The prefactor 6 below includes 2 from the reduced
// residual and the common exponential allowance of 3.
// Aggregate absolute envelopes only. The direct-tail proof retains the
// signed base block; the interpolating values retain the full complex Gram.
vector<Block> real_abs,cauchy_abs;
void prepare_bounds(){
    for(char k:{'E','Y'}){
        int n=1+(k=='E'?stride*p.size():ys.size());
        Block abs{k,'b',0,n,{},{},vector<I>(n*n)}, cauchy=abs;
        for(const Block& b:blocks)if(b.kind==k){
            I mod=1;
            if(b.mode=='c')mod=1/decay(b.param*(PI/6));
            if(b.mode=='g')mod=1/decay(b.param*square(PI/6));
            for(size_t j=0;j<b.M.size();++j){
                abs.M[j]=abs.M[j]+mag(b.M[j]);
                cauchy.M[j]=cauchy.M[j]+mod*mag(b.M[j]);
            }
        }
        real_abs.push_back(std::move(abs));
        cauchy_abs.push_back(std::move(cauchy));
    }
}
struct Envelope{I constant,linear;};
Envelope envelope(double upper){
    I H=I(upper)*1.5,H2=square(H),H3=H*H2, A=0,B=0;
    static const auto poly=[]{
        std::array<I,DEG+1> v;
        for(int i=0;i<=DEG;++i)v[i]=poly_bound(i);
        return v;
    }();
    for(const Block& b:cauchy_abs){
        I part=0,contact=0;
        if(b.kind=='E'){
            for(size_t i=0;i<p.size();++i){
                for(int k=0;k<stride;++k)
                    part=part+mag(b.M[1+stride*i+k])*pi32(p[i])*(1+H3)*poly[k];
                for(size_t j=0;j<p.size();++j){
                    I S=std::min(p[i].hi,(p[j]*H2).hi);
                    for(int k=0;k<stride;++k)for(int l=0;l<stride;++l)
                        part=part+mag(b.M[(1+stride*i+k)*b.n+1+stride*j+l])*pi32(S)*poly[k+l];
                }
            }
        }else{
            for(size_t i=0;i<ys.size();++i){
                contact=contact+mag(b.M[1+i])*square(ys[i])*(1+H2)/(4*PI);
                for(size_t j=0;j<ys.size();++j)
                    part=part+mag(b.M[(1+i)*b.n+1+j])*ys[i]*square(ys[j]*H)/(4*PI);
            }
        }
        A=A+part;B=B+contact;
    }
    return {H3+6*H2*B,H3*alpha*(1+H)+6*H2*A};
}
// Beyond U the unscaled contact is nonpositive uniformly in log(t).
// For Gaussian order k the sufficient crossover is
// max(2 a_min / p, sqrt((2 k + 1) / p)); check both inequalities below.
constexpr double U=768;
bool direct_tail_verified=false;
void negative_direct_tail(){
    if(ys.empty()){
        // Pure E: require a constant negative slowest Gaussian, m=0.
        // Bound all faster terms relative to exp(-p0 u^2).
        I p0=p.front(),res=0;
        for(const auto& b:blocks)for(size_t i=0;i<p.size();++i)for(int k=0;k<stride;++k){
            I w=b.M[(1+stride*i+k)*b.n]*pi32(p[i]);
            if(mag(w)==0)continue;
            if(i==0){
                need(k==0,"pure E slow order");
                res=res+(b.mode=='b'?w:I(mag(w)));
            }else{
                I x=(p[i]-p0)*U*U;
                need(x.lo>=k,"pure E direct tail monotonicity");
                res=res+mag(w)*lag_abs(k,p[i]*U*U)*decay(x);
            }
        }
        need(res.hi<0,"pure E tail sign");
        direct_tail_verified=true;
        std::cout<<"pure E tail <= "<<res.hi<<" times exp(-p0 u^2)\n";
        return;
    }
    I a0=ys.front(),res=0;
    for(const auto& b:blocks){
        if(b.kind=='Y'){
            for(size_t i=0;i<ys.size();++i){
                need(ys[i].lo>=a0.hi||i==0,"smallest Yukawa rate");
                I w=b.M[(i+1)*b.n]*square(ys[i])/(4*PI);
                if(b.mode!='b')w=mag(w);
                res=res+(i==0?w:I(std::max(0.,w.hi))*decay((ys[i]-a0)*U));
            }
        }else{
            for(size_t i=0;i<p.size();++i){
                I x=p[i]*U*U;
                // e^(a0*u-p*u^2) <= e^(-p*u^2/2).
                // u^(2k+1) e^(-p*u^2/2) decreases when p*u^2>=2k+1.
                need((p[i]*U/2-a0).lo>=0&&x.lo>=2*stride-1,"direct tail monotonicity");
                for(int k=0;k<stride;++k)
                    res=res+I(U)*mag(b.M[(1+stride*i+k)*b.n])*pi32(p[i])*lag_abs(k,x)*decay(x/2);
            }
        }
    }
    need(res.hi<0,"unscaled Delta radial tail sign");
    direct_tail_verified=true;
    std::cout<<"direct Delta tail / exp(-a_min*u) <= "<<res.hi<<" for u >= "<<U<<'\n';
}
// For x=s u^2, every monomial x^j exp(-x) attains its maximum on
// u>=u0 at x=max(j,s*u0^2). In particular the absolute-coefficient
// majorant decreases past sqrt(n/s), including n=12. No monotonicity
// assumption about the oscillatory polynomial or the pre-crossover range.
I lag_tail(int n,I xmin){
    I v=0;
    for(int j=0;j<=n;++j){I x=std::max(double(j),xmin.lo);v=v+std::abs(L[n][j])*power(x,j)*decay(x);}
    return v;
}
struct SmallScale{
    I Epair=0,Ypair=0,Yscaled=0;
    SmallScale(){
        std::array<I,DEG+1> Lmax;
        for(int k=0;k<=DEG;++k)Lmax[k]=lag_tail(k,0);
        for(const auto& B:real_abs){
            if(B.kind=='E'){
                for(size_t i=0;i<p.size();++i){
                    for(int k=0;k<stride;++k)
                        Epair=Epair+B.M[1+i*stride+k]*pi32(p[i])*Lmax[k];
                    for(size_t j=0;j<p.size();++j){
                        I pref=pi32(p[j]);
                        for(int k=0;k<stride;++k)for(int l=0;l<stride;++l)
                            Epair=Epair+B.M[(1+i*stride+k)*B.n+1+j*stride+l]*pref*Lmax[k+l];
                    }
                }
            }else{
                for(size_t i=0;i<ys.size();++i){
                    Yscaled=Yscaled+B.M[1+i]*square(ys[i])/(4*PI);
                    for(size_t j=0;j<ys.size();++j)
                        Ypair=Ypair+B.M[(1+i)*B.n+1+j]*ys[i]*square(ys[j])/(4*PI);
                }
            }
        }
    }
    // Real t<=b. For every scaled or pair Gaussian s<=p_j t^2
    // and both weight ratios <=1. Yukawa phi<=1 and a+b't>=a.
    I direct(double u0,double u1)const{
        I v=0;
        for(const auto& B:real_abs){
            if(B.kind=='E'){
                for(size_t i=0;i<p.size();++i)
                    for(int k=0;k<stride;++k)
                        v=v+u1*B.M[1+i*stride+k]*pi32(p[i])*lag_tail(k,p[i]*square(u0));
            }else{
                for(size_t i=0;i<ys.size();++i)
                    v=v+B.M[1+i]*square(ys[i])/(4*PI)*decay(ys[i]*u0);
            }
        }
        return v;
    }
    I bound(I b,I d,I contact)const{
        return square(b)*(b+2*(contact+square(b)*(Yscaled+d*(Ypair+b*Epair))));
    }
};
std::mutex outlock;
size_t tail_slabs=0;
double max_tail_ratio=0,min_tail_margin=std::numeric_limits<double>::infinity();
bool tail_slab(double a,double b,double cutoff){
    // Divide t*(1-alpha*(1+t)*u) + 2*(u*A+B) <= 0 by t*u > 0:
    // 1/u - alpha*(1+t) + 2*(A/t + B/(t*u)) <= 0.
    need(cutoff>=U,"direct tail cutoff");
    need(direct_tail_verified,"negative_direct_tail must precede tail_slab");
    // At a=0 the slowest Yukawa absorbs u*A0: u*A0+B_direct_Y < 0
    // uniformly for 0<t<=1, u>=U (pure E: A0<0). No division by a.
    // For a>0 we bound A0 separately. B_direct_Y alone is nonpositive
    // since negative_direct_tail used a nonnegative majorant for u*A0.
    I T=b,ts=square(T),den=0;
    for(const Block& B:real_abs){
        if(B.kind=='E'){
            for(size_t i=0;i<p.size();++i){
                I x=p[i]*square(I(a)*cutoff);
                for(int k=0;k<stride;++k){
                    den=den+mag(B.M[1+stride*i+k])*pi32(p[i])*ts*lag_tail(k,x);
                    if(a>0)den=den+mag(B.M[(1+stride*i+k)*B.n])*pi32(p[i])
                                      *lag_tail(k,p[i]*I(cutoff)*cutoff)/I(a);
                }
                for(size_t j=0;j<p.size();++j){
                    I q=p[j]*ts, s=p[i]*q/(p[i]+q),qlo=p[j]*square(I(a)),slo=p[i]*qlo/(p[i]+qlo);
                    // s(t)^(3/2)/t <= sqrt(s(b)) min(q_j*b, p_i/a).
                    I coef=p[j]*T;
                    if(a>0)coef=std::min(coef.hi,(p[i]/a).hi);
                    I pref=coef*root(s)/(PI*root(PI));
                    I sp=q/(p[i]+q),sq=p[i]/(p[i]+qlo);
                    I e[DEG+1];for(int k=0;k<2*stride-1;++k)e[k]=lag_tail(k,slo*cutoff*cutoff);
                    for(int k=0;k<stride;++k)for(int l=0;l<stride;++l)
                        den=den+mag(B.M[(1+stride*i+k)*B.n+1+stride*j+l])*pref*power(sp,k)*power(sq,l)*e[k+l];
                }
            }
        }else{
            for(size_t i=0;i<ys.size();++i){
                I v=ys[i];
                den=den+mag(B.M[i+1])*square(v)*T/(4*PI*cutoff)*decay(v*a*cutoff);
                for(size_t j=0;j<ys.size();++j){
                    I w=ys[j];
                    den=den+mag(B.M[(i+1)*B.n+1+j])*square(v*w)*T/(4*PI*(v+w*a))
                             *decay(I(std::min(v.lo,(w*a).lo))*cutoff);
                }
            }
        }
    }
    I inverse=1/I(cutoff),contacts=2*den,rhs=alpha*(1+I(a)),lhs=inverse+contacts;
    if(!(lhs.hi<=rhs.lo))return false;
    // Count only the accepted cutoff, excluding any subdivision retries.
    double ratio=divu(lhs.hi,rhs.lo),margin=(rhs-inverse-contacts).lo;
    std::lock_guard<std::mutex> guard(outlock);
    ++tail_slabs;
    max_tail_ratio=std::max(max_tail_ratio,ratio);
    min_tail_margin=std::min(min_tail_margin,margin);
    return true;
}
// Chebyshev-Lobatto degree 16. Tensor DCT-I coefficients enclose the actual
// interpolant. The closed-domain interpolation remainder in each coordinate is
// bounded by 4 M (width/(4r))^17: the nodal polynomial is a multiple of
// (x^2-1) U_15(x), of modulus at most 1 before the monic normalization.
// The one-dimensional interpolation norm is at most sqrt(2N)<6, as follows.
// Let w_j=1 (endpoints 1/2), x_j=cos(j*pi/N). From cosine orthogonality
// sum_j w_j T_k(x_j) T_l(x_j) = [k=l] N/(2 w_k). The cardinal polynomial
// l_j(x)=(2/N) w_j sum_k w_k T_k(x_j) T_k(x) hence satisfies
// sum_j l_j(x)^2/w_j <= (2/N) sum_k w_k = 2. Apply Cauchy-Schwarz.
// In two dimensions pointwise errors eps_ij in the node values contribute
// at most 2 sqrt(sum eps_ij^2). Do not distribute this correlated uncertainty
// independently into every DCT coefficient.
//
// These are separate discs for the two successive univariate errors:
// F - I_t I_u F = (1-I_t)F + I_t (1-I_u)F. We never rotate both
// coordinates at once. On the u disc about x in [c,d], r<=c/2
// implies |arg(w)|<=asin(r/x)<=pi/6. If r=r0 instead, |Im w|<=r0.
// Thus envelope() applies in either case, including c=0. The t disc
// only needs real u. Cauchy's derivative estimate at *every* real
// center gives |f^(17)|/17! <= M/r^17. Multiplying by the monic
// nodal bound 2^-15 (width/2)^17 gives the factor 4 above.
// I_t contributes at most sqrt(32)<6 to the u remainder, giving 24.
// The degree 12 of the Laguerre product affects M, not the DCT order.
// The default repeats Stage 4's narrower r and looser 34*4 bound.
bool conservative=true;
constexpr int N=16;
using Vec=std::array<I,N+1>;
using Grid=std::array<Vec,N+1>;
Vec nodes;
Grid dct;
void init_nodes(){
    Vec cs;
    cs[0]=1;cs[8]=0;cs[16]=-1;

    // Fill all half angles in increasing resolution, including reflected entries.
    for(int step=4;step>=1;step/=2)for(int k=step;k<8;k+=2*step){
        cs[k]=root((1+cs[2*k])/2);cs[16-k]=-cs[k];
    }
    for(int j=0;j<=N;++j){
        nodes[j]=(1+cs[j])/2;
        for(int k=0;k<=N;++k){
            int i=j*k%(2*N);if(i>N)i=2*N-i;
            dct[k][j]=cs[i]*I(2.)/N;
            if(k==0||k==N)dct[k][j]=dct[k][j]/2;
            if(j==0||j==N)dct[k][j]=dct[k][j]/2;
        }
    }
}
I node(double a,double b,int j){if(j==0)return b;if(j==N)return a;return I(a)+(I(b)-a)*nodes[j];}
Grid coefficients(const Grid& values){
    Grid tmp{},out{};
    for(int i=0;i<=N;++i)for(int j=0;j<=N;++j)for(int k=0;k<=N;++k)
        tmp[i][j]=tmp[i][j]+dct[i][k]*values[k][j];
    for(int i=0;i<=N;++i)for(int j=0;j<=N;++j)for(int k=0;k<=N;++k)
        out[i][j]=out[i][j]+dct[j][k]*tmp[i][k];
    return out;
}
Vec chebs(I x){
    Vec v;v[0]=1;v[1]=x;
    for(int i=2;i<=N;++i){
        I a=2*x*v[i-1]-v[i-2];
        v[i]={std::max(-1.,a.lo),std::min(1.,a.hi)};
    }
    return v;
}
struct Cell{double a,b,c,d;};
// Diagnostics only. Keep the tightest accepted leaf per panel and
// then per (theta,u) band. Lexicographic ties are schedule-independent.
using Sample=std::array<double,5>;
std::map<int,Sample> marginal;
void record_sample(const Sample& s){
    const double t=s[1], u=s[3];
    const int region=10*((t>=0.001)+(t>=0.1)+(t>=0.4)+(t>=0.8)+(t>=0.95))
                        +(u>=0.05)+(u>=0.25)+(u>=0.75)+(u>=1.5)+(u>=4)+(u>=64);
    auto result=marginal.emplace(region,s);
    if(!result.second)result.first->second=std::max(result.first->second,s);
}
std::atomic<long long> panels{0},accepted_panels{0},boxes{0},leaves{0},coarse{0};
std::atomic<bool> failed{false};

I map_coord(double a,double b,I x){return I(a)+(I(b)-a)*(1+x)/2;}
// Subtract a panel-dependent affine function of u and another of t*u
// multiplied by t^6 before DCT. Their bidegree is <=(7,1), so interpolation
// reproduces them exactly and the Cauchy error remains that of the original
// smooth part. Slopes and intercepts can be arbitrary finite binary numbers.
// Minimize the remaining piecewise linear functions on *every subcell*,
// including all interior knots and both endpoints, without a zero clamp.
struct Line{
    double x,y,s;
    explicit Line(I arg):x(arg.lo),y(hpoint(x).lo),s(0){
        if(arg.hi>x)s=(hpoint(arg.hi).lo-y)/(arg.hi-x);
        need(std::isfinite(s),"affine slope");
    }
    I operator()(I u)const{return y+s*(u-x);}
    double minimum(I u)const{
        double ans=std::min((hpoint(u.lo)-(*this)(u.lo)).lo,(hpoint(u.hi)-(*this)(u.hi)).lo);
        auto it=std::upper_bound(kn.begin(),kn.end(),u.lo,[](double v,I x){return v<x.lo;});
        for(;it!=kn.end() && it->lo<u.hi;++it)
            ans=std::min(ans,(hv[it-kn.begin()]-(*this)(*it)).lo);
        return ans;
    }
};
bool enclose_poly(const Grid& g,Cell box,double rem,Cell local,int depth,long long& accepted,
                  const Line& direct,const Line& scaled,Sample& worst){
    ++boxes;
    I x(local.a,local.b),y(local.c,local.d);
    Vec tx=chebs(x),uy=chebs(y);
    I v=g[0][0];
    for(int i=0;i<=N;++i){
        I q=i?g[i][0]:I(0);
        for(int j=1;j<=N;++j)q=q+g[i][j]*uy[j];
        v=v+q*tx[i];
    }
    I T=map_coord(box.a,box.b,x),u=map_coord(box.c,box.d,y);
    u.lo=std::max(0.,u.lo);
    I bound=v+rem;
    if(box.c<U)bound=bound-direct.minimum(u)-power(T,6)*scaled.minimum(T*u);
    if(bound.hi<=0){
        worst=std::max(worst,Sample{bound.hi,T.lo,T.hi,u.lo,u.hi});
        ++accepted;
        return true;
    }
    if(depth>=14)return false;
    double wt=local.b-local.a,wu=local.d-local.c;
    Cell first=local,last=local;
    if(wt>wu){first.b=last.a=(local.a+local.b)*.5;}
    else{first.d=last.c=(local.c+local.d)*.5;}
    return enclose_poly(g,box,rem,first,depth+1,accepted,direct,scaled,worst)&&enclose_poly(g,box,rem,last,depth+1,accepted,direct,scaled,worst);
}
using Nodes=vector<Radial>;
struct Worker{
    std::map<std::pair<double,double>,Nodes> cache;
    double r0;
    explicit Worker(double r0):r0(r0){}
    void prove(Cell b,int depth){
        if(failed.load())return;
        if(depth>=32){
            std::lock_guard<std::mutex> guard(outlock);
            std::cerr<<"refinement limit t="<<b.a<<","<<b.b<<" u="<<b.c<<","<<b.d<<'\n';
            throw std::runtime_error("interpolation refinement depth");
        }
        auto env=envelope_cached(b.b);
        I rt=I(b.a)/2;
        double ru=std::max(r0,(I(b.c)/(conservative?4:2)).lo);
        I M=env.constant+env.linear*(I(b.d)+ru);
        if(b.c<U&&(M-hmin(I(b.c,b.d))).hi<=0){++coarse;return;}
        I dt=I(b.b)-b.a,du=I(b.d)-b.c;
        I et=4*M*power(dt/(4*rt),17),eu=(conservative?136:24)*M*power(du/(4*I(ru)),17);
        auto key=std::make_pair(b.a,b.b);
        auto it=cache.find(key);
        if(it==cache.end()){
            Nodes vv;for(int j=0;j<=N;++j)vv.emplace_back(node(b.a,b.b,j));
            it=cache.emplace(key,std::move(vv)).first;
        }
        Line direct(I(b.c,b.d)),scaled(I(b.a,b.b)*I(b.c,b.d));
        // Far from equal scales the unsubtracted smooth part is small.
        // Avoid cancellation at zero hats by choosing both lines identically zero.
        if(b.b<.25)direct.s=direct.y=scaled.s=scaled.y=0;
        Grid values;
        I uncertainty=0;
        for(int j=0;j<=N;++j){
            I u=node(b.c,b.d,j);
            for(int i=0;i<=N;++i){
                values[i][j]=it->second[i].eval(u);
                I t=node(b.a,b.b,i);
                // Lower residual at this interpolation node. h range by Lipschitz-free endpoint/knot scan.
                if(values[i][j].lo>0){
                    auto hmax=[](I x){
                        double v=std::max(hpoint(x.lo).hi,hpoint(x.hi).hi);
                        auto start=std::lower_bound(kn.begin(),kn.end(),x.lo,[](I z,double v){return z.lo<v;});
                        for(;start!=kn.end()&&start->lo<=x.hi;++start)v=std::max(v,hv[start-kn.begin()].hi);
                        return v;
                    };
                    I lower=values[i][j]-hmax(u)-power(t,6)*hmax(t*u);
                    if(lower.lo>0){
                        std::lock_guard<std::mutex> lock(outlock);
                        std::cerr<<"positive residual at node t="<<t.lo<<" u="<<u.lo<<" lower="<<lower.lo<<'\n';
                        throw std::runtime_error("counterexample");
                    }
                }
                if(b.c<U)values[i][j]=values[i][j]-direct(u)-power(t,6)*scaled(t*u);
                I v=values[i][j];
                double mid=(v.lo+v.hi)*.5;
                uncertainty=uncertainty+square(I(mag(v-mid)));
                values[i][j]=mid;
            }
        }
        ++panels;
        long long accepted=0;
        Sample worst{-std::numeric_limits<double>::max(),0,0,0,0};
        if(enclose_poly(coefficients(values),b,(et+eu+2*root(uncertainty)).hi,{-1,1,-1,1},0,accepted,direct,scaled,worst)){
            std::lock_guard<std::mutex> guard(outlock);
            record_sample(worst);
            ++accepted_panels;
            leaves+=accepted;
            return;
        }
        Cell left=b,right=b;
        if(et.hi>eu.hi)left.b=right.a=(b.a+b.b)*.5;
        else left.d=right.c=(b.c+b.d)*.5;
        prove(left,depth+1);prove(right,depth+1);
    }
    std::map<double,Envelope> envs;
    Envelope envelope_cached(double b){
        auto it=envs.find(b);
        if(it==envs.end())it=envs.emplace(b,envelope(b)).first;
        return it->second;
    }
};
// Floor and ceiling of the alternating inverse tangent series in units
// of 2^-92. The first omitted positive term bounds the remainder. The
// largest denominator is 13*239^13 < 2^107.
std::pair<Wide,Wide> atan_bounds(Wide q,int terms){
    Wide lo=0,hi=0,unit=Wide(1)<<92,v=q;
    for(int i=0;i<terms;++i){
        Wide d=v*(2*i+1);
        if(i%2){lo-=ceil_div(unit,d);hi-=unit/d;}
        else{lo+=unit/d;hi+=ceil_div(unit,d);}
        v*=q*q;
    }
    return {lo,hi+ceil_div(unit,v*(2*terms+1))};
}
void self_tests(){
    auto [a,b]=atan_bounds(5,20);
    auto [c,d]=atan_bounds(239,6);
    Wide low=Wide(std::ldexp(PI.lo,51))<<41, high=Wide(std::ldexp(PI.hi,51))<<41;
    need(low<16*a-4*d && 16*b-4*c<high,"Machin pi");
    auto contains=[](I x,double y){return x.lo<=y&&y<=x.hi;};
    need(contains(decay(0),1)&&contains(cos_pt(PI),-1)&&contains(log_pt(1),0),"elementary");
    need(contains(cos_pt(PI/2-PI/2),1)&&contains(cos_pt(PI/2+PI/2),-1),"phase");
    need(L[4][0]==59.0625&&L[4][3]==-18&&L[8][8]==1&&L[12][12]==1&&
         L[12][0]==7905853580625./4096&&L[12][11]==-150,"Laguerre");
    need(ceil_div(17,8)==3&&ceil_div(24,8)==3,"rational ceiling");
    need(contains(root(4),2)&&contains(square(I(-1,2)),0),"interval");
    // Row (1,i), omega=pi/(2 log 2), t=1/2. Thus Q10=-1, Q01=1,
    // Q11=0. Swapping the two contact orientations reverses the signal.
    stride=1; alpha=1; p={1};
    blocks.push_back(Block{'E','c',PI/(2*log_pt(2)),2,{1,0,0,1},{0,1,-1,0},{1,1,1,1}});
    blocks.back().index();
    I value=Radial(.5).eval(1);
    I expected=.25*(-.25+2*(pi32(.25)*decay(.25)-pi32(1)*decay(1)));
    need(contains(value-expected,0)&&mag(value-expected)<1e-10&&value.hi<-.07,"directed sine");
    blocks.clear();p.clear();
    std::cout<<"unit self-tests PASS\n";
}
// Lower bound at a point using exactly the same parsed Gram and hats.
// For the extreme corner t is an interval enclosing the decimal 10^-30.
void witness(I t,double u,const char* label){
    I x=t*u;
    double h=std::max(hpoint(x.lo).hi,hpoint(x.hi).hi);
    for(size_t j=0;j<kn.size();++j)if(kn[j].lo>=x.lo&&kn[j].hi<=x.hi)h=std::max(h,hv[j].hi);
    I res=Radial(t).eval(u)-hpoint(u)-power(t,6)*h;
    if(res.lo>0){
        std::cerr<<"positive residual "<<label<<" lower="<<std::setprecision(17)<<res.lo<<'\n';
        throw std::runtime_error("counterexample");
    }
}
int main(int argc,char** argv){
    try{
        if(argc==2 && std::string(argv[1])=="--standard")conservative=false;
        else need(argc==1 || (argc==2 && std::string(argv[1])=="--conservative"),"remainder mode");
        std::cout<<(conservative?"DCT conservative c/4 136":"DCT standard c/2 24")<<'\n';
        static_assert(std::numeric_limits<double>::is_iec559);
        rounding();std::cout<<std::setprecision(17)<<"FE_UPWARD/FE_DOWNWARD and gradual underflow PASS\n";
        need((1074*log_unit(2)).hi<746&&(23*log_unit(2)).hi<16,"exp tail");
        init_laguerre();self_tests();read();init_nodes();
        witness(I(1)/power(10,30),1024,"extreme");
        witness(1,1024,"oscillatory");
        witness(.8125,.1875,"interior");
        prepare_bounds();
        negative_direct_tail();
        double r0=0.875/std::max({ys.empty()?0.:ys.back().hi,root(2*p.back()).hi,1.});
        // All widths must satisfy the radial-disc assumptions including an unsorted input.
        for(I w:p)need((2*w*square(I(r0))).hi<=1,"Gaussian Cauchy radius");
        for(I a:ys)need((a*r0).hi<=1,"Yukawa Cauchy radius");
        vector<std::pair<double,double>> ts,us;

        for(double a=0;a<U;){double b=std::min(U,a+std::max(r0*.75,a*.25));us.emplace_back(a,b);a=b;}
        SmallScale small;
        double t0=0x1p-12,fl=hmin({0,U});
        vector<I> direct;
        for(auto [a,b]:us){
            direct.push_back(small.direct(a,b));
            while(small.bound(t0,b,direct.back()).hi>hmin({a,b})){
                t0*=.5;need(t0>0x1p-52,"small scale floor");
            }
        }
        while(!tail_slab(0,t0,U)){t0*=.5;need(t0>0x1p-52,"small scale large radius");}
        std::cout<<"small theta in (0,"<<t0<<"] h floor "<<fl<<"; small-scale large-u tail PASS"<<std::endl;
        for(double a=t0;a<1;){double b=std::min(1.,a*1.25);ts.emplace_back(a,b);a=b;}
        std::reverse(ts.begin(),ts.end());
        std::atomic<size_t> next{0};
        int max_tail=0;
        auto start=std::chrono::steady_clock::now();
        vector<std::thread> threads;
        auto worker=[&]{
            try{
                rounding();
                while(!failed.load()){
                    size_t j=next++;
                    if(j>=ts.size())break;
                    Worker w(r0);
                    double tail=U;
                    while(!tail_slab(ts[j].first,ts[j].second,tail)){
                        tail*=2;need(tail<=1048576,"large-u tail cutoff");
                    }
                    {std::lock_guard<std::mutex> guard(outlock);max_tail=std::max(max_tail,int(tail));}
                    for(size_t l=0;l<us.size();++l){
                        auto [c,d]=us[l];
                        if(small.bound(ts[j].second,d,direct[l]).hi<=hmin({c,d}))++coarse;
                        else w.prove({ts[j].first,ts[j].second,c,d},0);
                    }
                    for(double c=U;c<tail;){double d=std::min(tail,c*1.15);w.prove({ts[j].first,ts[j].second,c,d},0);c=d;}
                    if(!failed.load()&&j%5==0){
                        std::lock_guard<std::mutex> guard(outlock);
                        std::cout<<"finished slab "<<j+1<<"/"<<ts.size()<<" panels="<<panels<<" boxes="<<boxes<<std::endl;
                    }
                }
                need(std::fegetround()==FE_UPWARD&&(_mm_getcsr()&0xe040)==0x4000,
                     "worker rounding mode changed");
                need(!std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO),"exceptional interval arithmetic in worker");
            }catch(const std::exception& e){failed=true;std::lock_guard<std::mutex> guard(outlock);std::cerr<<e.what()<<'\n';}
        };
        for(int th=1;th<2;++th)threads.emplace_back(worker);
        worker();
        for(auto& thread:threads)thread.join();
        need(!failed,"continuum verification failed");
        need(!std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO),"exceptional tail arithmetic");
        for(const auto& item:marginal){
            std::cout<<"marginal "<<item.first<<std::hexfloat;
            for(double v:item.second)std::cout<<" "<<v;
            std::cout<<std::defaultfloat<<'\n';
        }
        need(tail_slabs==ts.size()+1,"tail slab count");
        std::cout<<"PASS covering (0,1] x [0,infinity); theta slabs "<<ts.size()<<" initial radial panels "<<us.size()
                 <<" radial tail slabs "<<tail_slabs<<" greatest cutoff "<<max_tail<<" evaluated panels "<<panels<<" accepted panels "<<accepted_panels<<" polynomial boxes visited "<<boxes<<" accepted polynomial leaves "<<leaves
                 <<" absolute-envelope leaves "<<coarse<<" final compact-cover leaves "<<(leaves+coarse)<<" total threads 2"
                 <<" tail_slab max_ratio_upper "<<std::hexfloat<<max_tail_ratio<<" min_margin_lower "<<min_tail_margin
                 <<std::defaultfloat<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}

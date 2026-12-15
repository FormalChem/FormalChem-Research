// Included by verify_mellin.cpp after the shared interval and majorant routines.

Interval sqrt_enclosed(Interval x) {
    if (x.low<0) throw std::runtime_error("negative square-root argument");
    return {std::max(0.0,down(std::sqrt(x.low))),up(std::sqrt(x.high))};
}

Interval power_five_halves(Interval x) { return x*x*sqrt_enclosed(x); }

Interval exp_point(double x) {
    if (x<=0) return Interval(1);
    if (x>=64) return {0,0x1p-64};
    // |x/512| <= 1/8. The degree-12 Taylor remainder is < 2^-70.
    // Horner evaluation has 36 rounded basic operations, and its absolute
    // condition number is <= exp(1/8). Squaring nine times propagates
    // the relative error by <= 513. The 2^-34 radius exceeds this total.
    double v=x*0x1p-9, a=1;
    for (int j=12;j>=1;--j) a=1-v*a/j;
    for (int j=0;j<9;++j) a*=a;
    return {down(a*(1-0x1p-34)),up(a*(1+0x1p-34))};
}

Interval exp_negative(Interval x) {
    return {exp_point(x.high).low,exp_point(x.low).high};
}

struct GaussianTerm { Interval p2,q2,prod,w; };
struct GaussianEvaluation { Interval variance,weight; };
std::vector<GaussianTerm> gaussian_terms;

Interval variance_at(const GaussianTerm& z,Interval t) {
    Interval t2=t*t, q2t2=z.q2*t2;
    return (z.p2*q2t2)/(z.p2+q2t2);
}

Interval five_half_at(const GaussianTerm& z,Interval t) {
    return power_five_halves(z.prod/(z.p2+z.q2*t*t));
}

Interval gaussian_abs(Interval t, double u) {
    Interval total=0;
    for (const auto& z : gaussian_terms) {
        Interval minimum_v=variance_at(z,Interval(t.low));
        Interval x=minimum_v*Interval(u)*Interval(u);
        // (1+x/3) exp(-x/2) decreases for x>=0.
        total=total+Interval(magnitude(z.w))*five_half_at(z,Interval(t.low))*
                    (1+x/3)*exp_negative(x/2);
    }
    return ipow(Interval(t.high),3)*total;
}

double gaussian_upper(const Box& b) {
    auto [c1,m1]=lower_line({b.ul,b.uh},(b.ul+b.uh)/2);
    Interval tr(b.tl,b.th),ur(b.ul,b.uh);
    auto [c2,m2]=lower_line(tr*ur,((Interval(b.tl)+Interval(b.th))*(Interval(b.ul)+Interval(b.uh))/4).low);
    Interval t_lo=b.tl,t_hi=b.th,u_lo=b.ul,u_hi=b.uh;
    Interval dt=t_hi-t_lo,du=u_hi-u_lo;
    Interval t_error=alpha*u_hi+15*t_hi*t_hi*Interval(magnitude(c2))
                     +35*ipow(t_hi,3)*u_hi*Interval(magnitude(m2));
    Interval u_error=0;
    Interval rt=t_lo/8;
    Interval extended_t=t_hi+rt;
    Interval t_scale=2*u_hi*ipow(extended_t,6);
    Interval u_scale=2*ipow(t_hi,6);
    Interval inv_rt4=1/ipow(rt,4);
    Interval tail_factor=Interval(64)/47;
    for (const auto& z : gaussian_terms) {
        Interval v_min=variance_at(z,t_lo),v_max=variance_at(z,t_hi);
        Interval w=Interval(magnitude(z.w))*five_half_at(z,t_lo);
        Interval t_decay=exp_negative((Interval(15)/47)*v_min*u_lo*u_lo);
        Interval t_growth=1+tail_factor*v_max*u_hi*u_hi/3;
        t_error=t_error+w*power_five_halves(tail_factor)*t_scale*t_growth*t_decay*inv_rt4;
        double ru=std::max((1/(2*sqrt_enclosed(v_max))).low,(u_lo/8).low);
        Interval radius=ru;
        Interval ext_u=u_hi+radius;
        Interval u_growth=1+v_max*ext_u*ext_u/3;
        Interval square_min=u_lo*u_lo-2*u_lo*radius-radius*radius;
        Interval u_decay=2;
        if (square_min.low>=0) {
            u_decay=exp_negative(v_min*square_min/2);
        }
        u_error=u_error+w*u_scale*ext_u*u_growth*u_decay/ipow(radius,4);
    }
    Interval interpolation_error=(ipow(dt,4)*t_error+5*ipow(du,4)*u_error)/64;

    // For nodes 0, 1/4, 3/4 and 1 the nodal product is bounded by 1/64.
    // The inverse evaluation matrix gives Bernstein coefficients. Its
    // maximum row absolute sum is 5, bounding the interpolation operator.
    static const Interval control[4][4]{
        {1,0,0,0},{-Interval(10)/9,Interval(8)/3,-Interval(8)/9,Interval(1)/3},
        {Interval(1)/3,-Interval(8)/9,Interval(8)/3,-Interval(10)/9},{0,0,0,1}
    };
    static const double node[4]{0,0.25,0.75,1};
    Interval sampled[4][4];
    for (int i=0;i<4;++i) {
        Interval t=t_lo+Interval(node[i])*dt;
        Interval scale=2*ipow(t,6);
        for (int j=0;j<4;++j) {
            Interval u=u_lo+Interval(node[j])*du;
            sampled[i][j]=ipow(t,3)*(1-alpha*u*(1+t))-(c1+m1*u)-ipow(t,6)*(c2+m2*t*u);
        }
        for (const auto& z : gaussian_terms) {
            Interval v=variance_at(z,t), w=z.w*five_half_at(z,t)*scale;
            for (int j=0;j<4;++j) {
                Interval u=u_lo+Interval(node[j])*du;
                Interval x=v*u*u;
                sampled[i][j]=sampled[i][j]+w*u*(1-x/3)*exp_negative(x/2);
            }
        }
    }
    double max_control=-INFINITY;
    for(int i=0;i<4;++i) for(int j=0;j<4;++j) {
        Interval value=0;
        for(int a=0;a<4;++a) for(int c=0;c<4;++c)
            value=value+control[i][a]*control[j][c]*sampled[a][c];
        max_control=std::max(max_control,value.high);
    }
    return (Interval(max_control)+interpolation_error).high;
}

void verify_gaussian(const std::vector<Interval>& widths) {
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        Interval p=widths[i],q=widths[j];
        if (p.low<=0 || q.low<=0) throw std::runtime_error("nonpositive Gaussian width");
        gaussian_terms.push_back({p*p,q*q,2*p*q,coeff[i][j]});
    }
    double start=0x1p-13;
    // For theta <= start, drop the Gaussian factor in the absolute F bound.
    Interval small_f=0;
    for (const auto& z : gaussian_terms)
        small_f=small_f+Interval(magnitude(z.w))*power_five_halves(z.prod/z.p2);
    small_f=small_f*ipow(Interval(start),3);
    Interval small_penalty=alpha-2*small_f;
    if (small_penalty.low<=0) throw std::runtime_error("small-theta estimate is too weak");
    double small_u=(1/small_penalty).high;
    double small_floor=ipow(Interval(start),3).high;
    double floor_limit=INFINITY;
    for (int j=0;j<static_cast<int>(knots.size()) && knots[j].low<=small_u;++j)
        floor_limit=std::min(floor_limit,values[j].low);
    int j=segment_at(small_u);
    for (int k=std::max(0,j-1);k<=std::min(int(knots.size())-1,j+1);++k)
        if (small_u>=knots[k].low && (k+1==static_cast<int>(knots.size()) || small_u<=knots[k+1].high))
            floor_limit=std::min(floor_limit,h_at(Interval(small_u),k).low);
    if (floor_limit<small_floor) throw std::runtime_error("small-theta majorant floor");

    std::vector<Box> pending;
    long slabs=0;
    for (double tl=start; tl<1;) {
        double th=std::min(1.0,tl*1.125);
        double tail=2;
        Interval t(tl,th);
        while ((1-alpha*Interval(tail)*(1+Interval(tl))+2*Interval(tail)*gaussian_abs(t,tail)).high>0) {
            tail*=2;
            if (tail>65536) throw std::runtime_error("Gaussian tail estimate is too weak");
        }
        // To preserve the tail inequality, its affine upper bound must be decreasing.
        if ((-alpha*(1+Interval(tl))+2*gaussian_abs(t,tail)).high>=0)
            throw std::runtime_error("nondecreasing Gaussian tail bound");
        pending.push_back({tl,th,0,tail,0});
        ++slabs;
        tl=th;
    }
    while (!pending.empty()) {
        Box b=pending.back();
        pending.pop_back();
        ++boxes;
        deepest=std::max(deepest,b.depth);
        if (boxes%20000==0)
            std::cerr<<"Gaussian interval boxes: "<<boxes<<", pending: "<<pending.size()
                     <<", theta: "<<b.tl<<", u: "<<b.ul<<'\n';
        Interval ts(b.tl,b.th), us(b.ul,b.uh);
        Interval absolute_bound=1+Interval(b.uh)*2*gaussian_abs(ts,b.ul)
                               -alpha*Interval(b.ul)*(1+Interval(b.tl));
        if (absolute_bound.high<=0) continue;
        auto [c1,m1]=lower_line(us,b.ul);
        auto [c2,m2]=lower_line(ts*us,b.tl*b.ul);
        if ((ipow(ts,3)*absolute_bound-(c1+m1*us)-ipow(ts,6)*(c2+m2*ts*us)).high<=0) continue;
        if (gaussian_upper(b)<=0) continue;
        if (b.depth>=46) {
            std::cerr<<std::setprecision(17)<<"unresolved Gaussian box theta=["<<b.tl<<','<<b.th
                     <<"] u=["<<b.ul<<','<<b.uh<<"] after "<<boxes<<" boxes\n";
            throw std::runtime_error("Gaussian proof did not close at depth 46");
        }
        if ((b.th-b.tl)/b.tl>(b.uh-b.ul)/(0.08+b.ul)) {
            double mid=(b.tl+b.th)/2;
            pending.push_back({b.tl,mid,b.ul,b.uh,b.depth+1});
            pending.push_back({mid,b.th,b.ul,b.uh,b.depth+1});
        } else {
            double mid=(b.ul+b.uh)/2;
            pending.push_back({b.tl,b.th,b.ul,mid,b.depth+1});
            pending.push_back({b.tl,b.th,mid,b.uh,b.depth+1});
        }
    }
    std::cout<<"certified "<<slabs<<" Gaussian scale slabs, "<<boxes
             <<" interval boxes, maximum subdivision depth "<<deepest<<'\n';
}

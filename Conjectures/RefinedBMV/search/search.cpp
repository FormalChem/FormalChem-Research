#include "optimizer.hpp"

#include <atomic>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <thread>
#include <utility>

namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;
using LongMat = Matrix<long double>;
using LongSpectrum = std::array<long double,max_d>;

constexpr Target targets[] = {
    {3,3,3,1}, {3,4,3,1},
    {3,5,3,4}, {3,4,4,4}, {4,3,3,4},
    {3,6,3,1}, {3,7,3,1}, {3,5,4,1}, {3,6,4,1}, {3,3,5,1},
    {3,4,5,1}, {3,5,5,1}, {3,3,6,1}, {3,4,6,1},
    {4,4,3,1}, {4,5,3,1}, {4,3,4,1}, {4,4,4,1}, {4,5,4,1}, {4,3,5,1}, {4,4,5,1},
    {5,3,3,1}, {5,4,3,1}, {5,3,4,1}, {5,4,4,1}, {6,3,3,1}, {6,4,3,1}
};

struct Plan {
    Target target;
    Cycles cycles;
    std::vector<Configuration> configs;
    explicit Plan(Target t) : target(t), cycles(t) {
        for (bool exponential : {false,true})
            for (bool complex : {false,true})
                for (int rank=2; rank<=t.d; ++rank)
                    for (int regime=0; regime<int(regimes.size()); ++regime)
                        for (bool constrained : {false,true})
                            configs.push_back({exponential,complex,constrained,rank,regime,0});
    }
};

template<class R> Matrix<R> direct_power(const Matrix<R>& matrix,int exponent) {
    auto result=identity<R>(matrix.d);
    for (int k=0; k<exponent; ++k) result=result*matrix;
    return result;
}

struct Verification {
    long double lhs, rhs, min_a, min_b, comm;
    int rank;
};

Verification verify_long(Target t, Configuration cfg, const Point& p) {
    const auto [d,n,m,priority]=t;
    LongSpectrum a{}, x{}, b_eigenvalues{};
    LongMat b(d), weighted(d);
    long double rhs=0;
    if (cfg.exponential) {
        std::vector<long double> parameters(p.begin(),p.end());
        auto beta=unpack(parameters,d,d,cfg.complex);
        auto be=eigen(beta);
        const auto shift=eigen_max(be);
        LongMat h(d);
        for (int i=0; i<d; ++i) {
            a[i]=std::exp(parameters[i]);
            b_eigenvalues[i]=std::exp(be.values[i]-shift);
            for (int j=0; j<d; ++j) h(i,j)=static_cast<long double>(m)*beta(i,j);
            h(i,i)+=n*parameters[i]-m*shift;
        }
        b=spectral(be,b_eigenvalues);
        const auto he=eigen(h);
        for (int i=0; i<d; ++i) rhs+=std::exp(he.values[i]);
    } else {
        std::vector<long double> v(p.begin()+d,p.end());
        b=gram(v,d,cfg.rank,cfg.complex);
        const auto scale=trace(b);
        for (auto& entry : b.entries) entry/=scale;
        for (int i=0; i<d; ++i) {
            x[i]=p[i];
            a[i]=ipow(x[i],m);
            for (int j=0; j<d; ++j) weighted(i,j)=ipow(x[i],n)*b(i,j);
        }
        rhs=trace(direct_power(weighted,m));
        b_eigenvalues=eigen(b).values;
    }
    const auto lhs=trace(coefficients(n+m,m,a,b)[m])/choose(n+m,m);
    const auto min_a=*std::min_element(a.begin(),a.begin()+d);
    const auto min_b=*std::min_element(b_eigenvalues.begin(),b_eigenvalues.begin()+d);
    const auto max_b=*std::max_element(b_eigenvalues.begin(),b_eigenvalues.begin()+d);
    const auto rank=std::count_if(b_eigenvalues.begin(),b_eigenvalues.begin()+d,
                                 [=](long double val) { return val>max_b*rank_relative_tolerance; });
    long double aa=0,bb=0,cc=0;
    for (int i=0; i<d; ++i) {
        aa+=a[i]*a[i];
        for (int j=0; j<d; ++j) {
            const auto square=std::norm(b(i,j));
            bb+=square;
            cc+=ipow(a[i]-a[j],2)*square;
        }
    }
    return {lhs,rhs,min_a,min_b,std::sqrt(cc/(aa*bb)),int(rank)};
}

void candidate_json(std::ostream& out, Target t, Configuration cfg, const Minimum& min,
                    bool audit) {
    if (min.p.empty()) {
        out << "null";
        return;
    }
    const auto& e=min.e;
    out << "{\"ratio\":" << e.value << ",\"ratio_lhs\":" << e.ratio_lhs()
        << ",\"lhs\":" << e.lhs << ",\"rhs\":" << e.rhs << ",\"delta\":" << e.delta
        << ",\"commutator\":" << e.comm << ",\"numerical_rank\":" << numerical_rank(e.b)
        << ",\"parameters\":[";
    for (std::size_t i=0; i<min.p.size(); ++i) out << (i ? "," : "") << min.p[i];
    out << ']';
    if (audit || e.ratio_lhs()<verify_threshold) {
        const auto v=verify_long(t,cfg,min.p);
        out << ",\"long_double\":{\"lhs\":\"" << v.lhs << "\",\"rhs\":\"" << v.rhs
            << "\",\"delta\":\"" << v.lhs-v.rhs << "\",\"min_eig_a\":\"" << v.min_a
            << "\",\"min_eig_b\":\"" << v.min_b << "\",\"commutator\":\"" << v.comm
            << "\",\"rank\":" << v.rank << '}';
    }
    out << '}';
}

void crosscheck() {
    double abs_error=0, rel_error=0, rhs_error=0, stable_error=0, grad_error=0, eigen_error=0;
    long double extended_rel_error=0;
    int trials=0, gradients=0;
    Random rng(0x0b355157ULL);
    for (Target t : targets) {
        Plan plan(t);
        for (bool complex : {false,true}) {
            for (int trial=0; trial<24; ++trial) {
                Configuration cfg{false,complex,false,2+trial%(t.d-1),trial%5,trial%6};
                const auto [p,bounds]=initialize(t,cfg,rng);
                const Objective obj{t,plan.cycles,false,complex,cfg.rank};
                const auto e=obj(p);
                Spectrum a{};
                for (int i=0; i<t.d; ++i) a[i]=ipow(p[i],t.m);
                const auto dp=trace(coefficients(t.n+t.m,t.m,a,e.b)[t.m])/choose(t.n+t.m,t.m);
                const auto cycle=plan.cycles.lhs(a,e.b);
                const auto ext=verify_long(t,cfg,p);
                abs_error=std::max(abs_error,std::abs(dp-cycle));
                rel_error=std::max(rel_error,std::abs(dp-cycle)/std::abs(dp));
                rhs_error=std::max(rhs_error,double(std::abs(e.rhs-ext.rhs)/ext.rhs));
                stable_error=std::max(stable_error,std::abs(dp-e.lhs)/std::abs(dp));
                extended_rel_error=std::max(extended_rel_error,std::abs(cycle-ext.lhs)/ext.lhs);
                ++trials;
                if (trial<6) {
                    for (bool exponential : {false,true}) {
                        cfg.exponential=exponential;
                        auto [q,limit]=initialize(t,cfg,rng);
                        const Objective fn{t,plan.cycles,exponential,complex,cfg.rank};
                        // Finite differences at exactly zero high-eigenvalue columns are ill-conditioned.
                        if (fn(q).rhs<1e-6) {
                            if (exponential) {
                                q[2*t.d-1]=8.;
                            } else {
                                const int stride=complex ? 2 : 1;
                                q[t.d+(t.d-1)*stride]+=.2;
                            }
                        }
                        const auto val=fn(q);
                        Point direction(q.size());
                        constexpr double step=5e-7;
                        for (std::size_t i=0; i<q.size(); ++i) {
                            if (q[i]-limit.lo[i]>step && limit.hi[i]-q[i]>step)
                                direction[i]=2*uniform(rng)-1;
                        }
                        Point hi=q,lo=q;
                        axpy(hi,step,direction);
                        axpy(lo,-step,direction);
                        double numeric=(fn(hi).value-fn(lo).value)/(2*step);
                        double analytic=dot(direction,val.grad);
                        const double error=std::abs(numeric-analytic)/(1+std::abs(analytic));
                        if (error>grad_error && error>3e-7)
                            std::cerr << t.d << ' ' << t.n << ' ' << t.m << " T " << trial << " L "
                                      << exponential << " C " << complex << " r " << val.value << " lhs "
                                      << val.lhs << " rhs " << val.rhs << " g " << numeric << ' ' << analytic << '\n';
                        grad_error=std::max(grad_error,error);
                        ++gradients;
                        if (exponential) {
                            const auto h=unpack(q,t.d,t.d,complex);
                            const auto eig=eigen(h);
                            const auto h_rebuilt=spectral(eig,eig.values);
                            for (int k=0; k<t.d*t.d; ++k)
                                eigen_error=std::max(eigen_error,std::abs(h.entries[k]-h_rebuilt.entries[k]));
                        }
                    }
                }
            }
        }
    }
    std::cout << std::setprecision(18)
              << "{\"dp_cycle_trials\":" << trials << ",\"complex_dp_cycle_trials\":" << trials/2
              << ",\"max_abs_dp_cycle\":" << abs_error << ",\"max_rel_dp_cycle\":" << rel_error
              << ",\"max_rel_long_double_dp_cycle\":" << extended_rel_error
              << ",\"max_rel_rhs_power\":" << rhs_error << ",\"max_rel_stable_lhs\":" << stable_error
              << ",\"gradient_directions\":" << gradients << ",\"max_scaled_gradient_error\":" << grad_error
              << ",\"max_eigen_reconstruction_error\":" << eigen_error
              << ",\"long_double_mantissa_bits\":" << std::numeric_limits<long double>::digits
              << "}\n";
    if (!(abs_error<1e-13 && rel_error<1e-13 && extended_rel_error<1e-13 &&
          rhs_error<1e-13 && stable_error<1e-13 && grad_error<3e-7 && eigen_error<1e-12))
        throw std::runtime_error("cross-check failed");
}

void campaign(const fs::path& directory, int seconds, int threads, int effort, int cap, unsigned long long seed) {
    if (threads<1 || threads>15 || seconds<1 || effort<1 || cap<1)
        throw std::invalid_argument("expected 1–15 workers and positive seconds, effort and restart cap");
    if (!fs::create_directory(directory)) throw std::runtime_error("output directory already exists");
    std::vector<Plan> plans;
    std::vector<int> roster;
    Random scheduler(seed);
    for (std::size_t k=0; k<std::size(targets); ++k) {
        plans.emplace_back(targets[k]);
        auto& configs=plans.back().configs;
        std::shuffle(configs.begin(),configs.end(),scheduler);
        for (int copy=0; copy<targets[k].priority; ++copy) roster.push_back(k);
    }
    std::shuffle(roster.begin(),roster.end(),scheduler);
    auto started=Clock::now();
    auto elapsed=[&] { return std::chrono::duration<double>(Clock::now()-started).count(); };
    std::atomic<int> ticket{0};
    std::atomic<bool> stop{false};
    std::array<int,std::size(targets)> issued{};
    std::mutex schedule_lock;
    std::exception_ptr failure;
    std::vector<std::thread> workers;
    for (int worker=0; worker<threads; ++worker) {
        workers.emplace_back([&,worker] {
            try {
                std::ofstream out(directory/("worker-"+std::to_string(worker)+".jsonl"));
                out.exceptions(std::ios::failbit|std::ios::badbit);
                out << std::setprecision(std::numeric_limits<long double>::max_digits10);
                while (!stop && elapsed()<seconds) {
                    int id, target_index, local;
                    {
                        std::lock_guard<std::mutex> lock(schedule_lock);
                        id=ticket++;
                        if (id>=cap) break;
                        target_index=roster[id%roster.size()];
                        local=issued[target_index]++;
                    }
                    const Plan& plan=plans[target_index];
                    const Target t=plan.target;
                    const int round=local/plan.configs.size();
                    Configuration cfg=plan.configs[local%plan.configs.size()];
                    cfg.seed=(local%plan.configs.size()+round)%seeds.size();
                    Random rng(seed ^ (0x9e3779b97f4a7c15ULL*(id+1)));
                    auto [point,bounds]=initialize(t,cfg,rng);
                    const Objective objective{t,plan.cycles,cfg.exponential,cfg.complex,cfg.rank};
                    const double begin=elapsed();
                    const int budget=effort*(t.priority>1 ? 2 : 1);
                    Optimizer solver{objective,bounds,cfg.constrained,{}};
                    auto run=solver.run(std::move(point),rng,budget);
                    const double end=elapsed();
                    out << "{\"id\":" << id << ",\"target\":[" << t.d << ',' << t.n << ',' << t.m
                        << "],\"model\":\"" << (cfg.exponential ? "L" : "E")
                        << "\",\"field\":\"" << (cfg.complex ? "complex" : "real")
                        << "\",\"seed_rank\":" << cfg.rank << ",\"regime\":\"" << regimes[cfg.regime]
                        << "\",\"seed\":\"" << seeds[cfg.seed] << "\",\"constrained\":"
                        << (cfg.constrained ? "true" : "false") << ",\"start_s\":" << begin
                        << ",\"end_s\":" << end << ",\"evaluations\":" << run.evaluations
                        << ",\"invalid\":" << run.invalid << ",\"overall\":";
                    candidate_json(out,t,cfg,run.overall,true);
                    out << ",\"noncommuting\":";
                    candidate_json(out,t,cfg,run.noncommuting,true);
                    out << ",\"material_negative\":[";
                    for (std::size_t i=0; i<run.material_negative.size(); ++i) {
                        if (i) out << ',';
                        candidate_json(out,t,cfg,run.material_negative[i],true);
                    }
                    out << "]}\n";
                }
            } catch (...) {
                stop=true;
                std::lock_guard<std::mutex> lock(schedule_lock);
                if (!failure) failure=std::current_exception();
            }
        });
    }
    for (auto& worker : workers) worker.join();
    if (failure) std::rethrow_exception(failure);
    std::ofstream meta(directory/"campaign.json");
    meta.exceptions(std::ios::failbit|std::ios::badbit);
    meta << std::setprecision(16) << "{\"seed\":" << seed << ",\"requested_s\":" << seconds
         << ",\"workers\":" << threads << ",\"base_lbfgs_iterations\":" << effort
         << ",\"jacobi_relative_tolerance\":\"4*epsilon^2\""
         << ",\"restart_cap\":" << cap << ",\"wall_s\":" << elapsed() << ",\"restarts\":"
         << std::accumulate(issued.begin(),issued.end(),0) << "}\n";
    std::cout << "campaign completed in " << elapsed() << " seconds\n";
}

int main(int argc,char** argv) {
    try {
        if (argc==2 && std::string(argv[1])=="check") {
            crosscheck();
        } else if (argc==8 && std::string(argv[1])=="run") {
            crosscheck();
            campaign(argv[2],std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5]),
                     std::stoi(argv[6]),std::stoull(argv[7]));
        } else {
            std::cerr << "Usage: bmv check | bmv run OUTPUT_DIR SECONDS WORKERS EFFORT RESTART_CAP SEED\n";
            return 2;
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}

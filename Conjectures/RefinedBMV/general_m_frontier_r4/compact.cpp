// Binary64 interval verification on dyadic spectral rectangles.
// Every rounded elementary operation is padded by more than one ulp.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
struct I {
    double l,u;
    I(double x=0):l(x),u(x){}
    I(double x,double y):l(x),u(y){}
};
const double eps=0x1p-50, tiny=0x1p-1000;
double lower(double x){return x-(abs(x)*eps+tiny);}
double upper(double x){return x+(abs(x)*eps+tiny);}
I operator+(I x,I y){return {lower(x.l+y.l),upper(x.u+y.u)};}
I operator-(I x,I y){return {lower(x.l-y.u),upper(x.u-y.l)};}
I operator*(I x,I y){
    if(x.l>=0 && y.l>=0)return {lower(x.l*y.l),upper(x.u*y.u)};
    double a=x.l*y.l,b=x.l*y.u,c=x.u*y.l,d=x.u*y.u;
    return {lower(min({a,b,c,d})),upper(max({a,b,c,d}))};
}
I operator/(I x,I y){
    if(y.l<=0 && y.u>=0)throw runtime_error("division across zero");
    return x*I(lower(1/y.u),upper(1/y.l));
}
I exponential(I x){
    int halves=0;
    while(max(abs(x.l),abs(x.u))>0.25){x=x*I(0.5);++halves;}
    // e^(1/4) (1/4)^19/19! < 2^-90
    I y=1;
    for(int i=18;i>=1;--i)y=I(1)+x*y/I(i);
    y=y+I(-0x1p-90,0x1p-90);
    while(halves--) y=y*y;
    return y;
}
using Slot=array<int,4>;
using Row=array<I,12>;
vector<Slot> slots;
map<Slot,int> index_of;
int id(int a,int b,int c,int d){
    Slot s={a,b,c,d};sort(s.begin(),s.end());return index_of.at(s);
}
const array<array<int,2>,3> edges={{{0,1},{0,2},{1,2}}};
vector<array<int,3>> binary_id;
array<int,3> tri_id;
using Key=tuple<double,double,int>;
map<Key,Row> memo;
Row weights(double alpha,double beta,int n){
    Key key={alpha,beta,n};
    auto found=memo.find(key);
    if(found!=memo.end())return found->second;
    I e=n?I(1)/I(n):I(0);
    I h[]={0,-alpha,-(alpha+beta)};
    // All coordinate endpoints and their sums are exact dyadics on our boxes.
    I y[3];
    I jets[3][4];
    for(int i=0;i<3;++i){
        y[i]=n?(exponential(h[i]*e)-I(1))/e:h[i];
        I pre=1;
        for(int j=0;j<=3;++j){
            jets[i][j]=pre*exponential(h[i]*(I(1)+I(3-j)*e));
            pre=pre*(I(1)+I(3-j)*e)/I(j+1);
        }
    }
    I normal=I(6)/((I(1)+e)*(I(1)+I(2)*e)*(I(1)+I(3)*e));
    Row w;
    for(size_t t=0;t<slots.size();++t){
        Slot s=slots[t];
        I val[4],mean=0;
        for(int i=0;i<4;++i){val[i]=jets[s[i]][0];mean=mean+h[s[i]];}
        for(int j=1;j<4;++j)for(int i=0;i<4-j;++i){
            val[i]=s[i]==s[i+j]?jets[s[i]][j]:(val[i+1]-val[i])/(y[s[i+j]]-y[s[i]]);
        }
        w[t]=normal*val[0]-exponential(mean*I(0.25));
    }
    if(memo.size()>30000)memo.clear();
    memo.emplace(key,w);
    return w;
}
// Each basis p^q is converted to (X+Y+Z)^i(Y+Z)^j Z^k.
using Exp=array<int,3>;
vector<Exp> powers;
struct Output {int p;int c;};
vector<vector<Output>> rows;
int choose(int a,int b){
    if(b<0 || b>a)return 0;
    int res=1;
    for(int i=1;i<=b;++i)res=res*(a+1-i)/i;
    return res;
}
struct Term{int p,f;array<int,4> slots;};
vector<Term> terms;
void prepare(){
    for(int a=0;a<3;++a)for(int b=a;b<3;++b)for(int c=b;c<3;++c)for(int d=c;d<3;++d)
        if(a!=d){Slot key={a,b,c,d};index_of[key]=slots.size();slots.push_back(key);}
    for(auto edge:edges){
        int i=edge[0],j=edge[1];
        binary_id.push_back({id(i,i,i,j),id(i,i,j,j),id(i,j,j,j)});
        int k=3-i-j;tri_id[k]=id(k,k,i,j);
    }
    // The fourth column is v, the fourth row is xyz*v^T. Its last diagonal is c.
    // 0..5 diagonal edge incidences, 6..8 off-diagonals, 9..11 v,
    // 12..14 c square coefficients, 15..17 c cross coefficients (opposite edge).
    struct Atom{Exp p;int w;};
    vector<Atom> mat[4][4];
    for(int e=0;e<3;++e){
        int i=edges[e][0],j=edges[e][1];
        Exp p={0,0,0};p[e]=1;
        mat[i][i].push_back({p,2*e});mat[j][j].push_back({p,2*e+1});
        mat[i][j]=mat[j][i]={{p,6+e}};
        p[e]=2;mat[3][3].push_back({p,12+e});
        p={1,1,1};p[e]=0;mat[3][3].push_back({p,15+e});
    }
    for(int i=0;i<3;++i){mat[i][3]={{{0,0,0},9+i}};mat[3][i]={{{1,1,1},9+i}};}
    map<pair<Exp,array<int,4>>,int> acc;
    array<int,4> pi={0,1,2,3};
    do{
        int s=1;for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)if(pi[i]>pi[j])s=-s;
        for(auto a:mat[0][pi[0]])for(auto b:mat[1][pi[1]])for(auto c:mat[2][pi[2]])for(auto d:mat[3][pi[3]]){
            Exp p;for(int i=0;i<3;++i)p[i]=a.p[i]+b.p[i]+c.p[i]+d.p[i];
            array<int,4> t={a.w,b.w,c.w,d.w};sort(t.begin(),t.end());acc[{p,t}]+=s;
        }
    }while(next_permutation(pi.begin(),pi.end()));
    for(auto &item:acc)if(item.second){
        Exp p=item.first.first;auto it=find(powers.begin(),powers.end(),p);
        if(it==powers.end()){powers.push_back(p);it=powers.end()-1;}
        terms.push_back({int(it-powers.begin()),item.second,item.first.second});
    }
    Exp order={0,1,2};
    do{
        for(int i=0;i<=5;++i)for(int j=0;j<=5-i;++j){
            vector<Output> row;
            for(int k=0;k<int(powers.size());++k){
                auto p=powers[k];int a=p[order[0]],b=p[order[1]];
                int f=choose(a,i)*choose(a-i+b,j);
                if(f)row.push_back({k,f});
            }
            if(!row.empty())rows.push_back(row);
        }
    }while(next_permutation(order.begin(),order.end()));
}
double mid(I x){return (x.l+x.u)*0.5;}
double err(I x,double m){return upper(max(m-x.l,x.u-m));}
bool certify(double a,double b,double c,double d,int first,int last){
    Row lo=weights(a,c,last),hi=weights(b,d,first);
    I change[]={1,exponential(I(b-a)),exponential(I((b-a)+(d-c)))};
    Row w;
    for(int k=0;k<12;++k){
        I scale=change[slots[k][3]];
        w[k]=I((lo[k]/scale).l,(hi[k]*scale).u);
    }
    I t[18];double eta[3];
    for(int i=0;i<3;++i){t[9+i]=mid(w[tri_id[i]]);eta[i]=err(w[tri_id[i]],t[9+i].l);}
    for(int e=0;e<3;++e){
        int i=edges[e][0],j=edges[e][1],k=3-i-j;
        I h=w[binary_id[e][1]]*I(0.5);
        double m=mid(h),r=err(h,m);
        t[2*e]=(w[binary_id[e][0]]-I(r)-I(eta[i])*I(0.5)).l;
        t[2*e+1]=(w[binary_id[e][2]]-I(r)-I(eta[j])*I(0.5)).l;
        t[6+e]=m;t[12+e]=h.l;
        t[15+e]=(w[tri_id[k]]-(I(eta[i])+I(eta[j]))*I(0.5)).l;
        if(t[2*e].l<=0 || (t[2*e]*t[2*e+1]-I(m)*I(m)).l<=0)return false;
    }
    // Axes are arbitrary positive exact binary64 numbers, chosen heuristically.
    double h[]={0,-(a+b)*0.5,-(a+b+c+d)*0.5};
    I axes[3][6];
    for(int e=0;e<3;++e){
        auto ij=edges[e];
        double scale=1/(exp(h[ij[0]]/2)-exp(h[ij[1]]/2));
        if(!isfinite(scale)||scale<=0)throw runtime_error("invalid chart axis");
        axes[e][0]=1;for(int j=1;j<=5;++j)axes[e][j]=axes[e][j-1]*I(scale);
    }
    array<I,21> pol{};
    for(auto &m:terms){
        auto v=m.slots;
        pol[m.p]=pol[m.p]+I(m.f)*(t[v[0]]*t[v[1]])*(t[v[2]]*t[v[3]]);
    }
    for(size_t i=0;i<powers.size();++i)for(int e=0;e<3;++e)pol[i]=pol[i]*axes[e][powers[i][e]];
    for(auto &row:rows){
        double sum=0;
        for(auto entry:row)sum=lower(sum+lower(pol[entry.p].l*entry.c));
        if(!(sum>=0))return false;
    }
    return true;
}
struct Box{double a,b,c,d;int depth;};
int main(int argc,char** argv){
    if(argc!=8 || !numeric_limits<double>::is_iec559 || numeric_limits<double>::digits!=53)return 2;
    prepare();
    double a=stod(argv[1]),b=stod(argv[2]),c=stod(argv[3]),d=stod(argv[4]);
    int first=stoi(argv[5]),last=stoi(argv[6]),limit=stoi(argv[7]);
    if(limit==-1){
        unsigned failures=0;
        for(int i=0;i<=12;++i)for(int j=0;j<=12;++j){
            double x=a+(b-a)*i/12,y=c+(d-c)*j/12;
            if(!certify(x,x,y,y,first,last))++failures;
        }
        cout<<failures<<endl;
        return 0;
    }
    vector<Box> pending={{a,b,c,d,0}};
    array<uint64_t,50> count{};uint64_t missing=0;
    while(!pending.empty()){
        auto q=pending.back();pending.pop_back();
        if(certify(q.a,q.b,q.c,q.d,first,last)){++count[q.depth];continue;}
        if(q.depth==limit){++missing;continue;}
        Box l=q,r=q;l.depth=r.depth=q.depth+1;
        if(q.b-q.a>=q.d-q.c)l.b=r.a=(q.a+q.b)/2;
        else l.d=r.c=(q.c+q.d)/2;
        pending.push_back(l);pending.push_back(r);
    }
    cout<<"{\"n_first\":"<<first<<",\"n_last\":"<<last<<",\"depth_limit\":"<<limit<<",\"unresolved\":"<<missing<<",\"count\":[";
    for(int i=0;i<=limit;++i){if(i)cout<<",";cout<<count[i];}
    cout<<"]}"<<endl;
}

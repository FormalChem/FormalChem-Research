// Integer Newton transforms in two log gaps. Every digit is an M-polynomial coefficient.
#include <algorithm>
#include <climits>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
extern "C" {
struct Z { int alloc,sz; unsigned long* data; };
extern const int __gmp_bits_per_limb;
void __gmpz_init(Z*); void __gmpz_clear(Z*); void __gmpz_set(Z*,const Z*);
void __gmpz_set_ui(Z*,unsigned long); int __gmpz_set_str(Z*,const char*,int);
void __gmpz_add(Z*,const Z*,const Z*); void __gmpz_addmul_ui(Z*,const Z*,unsigned long);
void __gmpz_mul_ui(Z*,const Z*,unsigned long); void __gmpz_mul_2exp(Z*,const Z*,unsigned long);
}
struct Int : Z {
    Int(){__gmpz_init(this);}
    ~Int(){__gmpz_clear(this);}
    Int(const Int&)=delete;
    Int& operator=(const Int&)=delete;
};
struct Rate {int slope, intercept;};
struct Term {int x,y; Int val;};

void advance(Int& val, const Rate& high, const Rate& low, int n, int bits, Int& temp){
    unsigned long slope=high.slope-low.slope;
    long offset=long(slope)*n+high.intercept-low.intercept;
    if(high.slope<low.slope || offset<=0)throw runtime_error("crossed rates");
    if(!val.sz)return;
    if(!slope){__gmpz_mul_ui(&val,&val,offset);return;}
    __gmpz_mul_ui(&temp,&val,slope);
    __gmpz_mul_2exp(&temp,&temp,bits);
    __gmpz_addmul_ui(&temp,&val,offset);
    swap(static_cast<Z&>(temp),static_cast<Z&>(val));
}
int main(){
    if(CHAR_BIT!=8 || sizeof(unsigned long)!=8 || __gmp_bits_per_limb!=64)return 3;
    ios::sync_with_stdio(false);
    int nx,ny,nz,n,bits;
    if(!(cin>>nx>>ny>>nz>>n>>bits) || bits<=0 || bits%64 || nx<1 || ny<1 || nz<1)return 3;
    vector<Rate> x(nx),y(ny);
    for(auto* axis:{&x,&y})for(auto& r:*axis)cin>>r.slope>>r.intercept;
    vector<Term> table(nz);
    Int temp,sum;
    for(auto& cell:table){
        cin>>cell.x>>cell.y;
        if(cell.x<0 || cell.x>=nx || cell.y<0 || cell.y>=ny)return 3;
        for(int d=12;d>=0;--d){
            string s;
            if(!(cin>>s) || __gmpz_set_str(&temp,s.c_str(),10))return 3;
            __gmpz_mul_2exp(&cell.val,&cell.val,bits);
            __gmpz_add(&cell.val,&cell.val,&temp);
        }
    }
    vector<Int> row(nx);
    uint64_t positive=0, zeros=0, nonzero=0;
    int degree=-1, stride=bits/64;
    for(int l=0;l<ny;++l){
        for(auto& a:row)__gmpz_set_ui(&a,0);
        for(auto& cell:table){
            if(cell.y<l)continue;
            __gmpz_add(&row[cell.x],&row[cell.x],&cell.val);
            if(cell.y>l)advance(cell.val,y[cell.y],y[l],n,bits,temp);
        }
        for(int k=0;k<nx;++k){
            __gmpz_set_ui(&sum,0);
            for(int i=k;i<nx;++i)__gmpz_add(&sum,&sum,&row[i]);
            if(sum.sz<0){
                cout<<"negative "<<k<<" "<<l<<" -1\n";return 2;
            }
            int digits=(sum.sz+stride-1)/stride;
            if(digits>13+k+l)return 3;
            for(int d=0;d<digits;++d){
                int end=min(sum.sz,(d+1)*stride);
                if(end==(d+1)*stride && (sum.data[end-1]>>63)){
                    cout<<"negative "<<k<<" "<<l<<" "<<d<<"\n";return 2;
                }
                bool present=false;
                for(int j=d*stride;j<end && !present;++j)present=bool(sum.data[j]);
                if(present)++positive;else ++zeros;
            }
            zeros+=13+k+l-digits;
            if(digits){++nonzero;degree=max(degree,digits-1);}
            for(int i=k+1;i<nx;++i)advance(row[i],x[i],x[k],n,bits,temp);
        }
    }
    cout<<"passed "<<positive<<" "<<zeros<<" "<<nonzero<<" "<<degree<<"\n";
}

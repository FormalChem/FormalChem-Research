// Integer-polynomial Newton certificates.  GMP is used solely for exact integers.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
extern "C" {
extern const int __gmp_bits_per_limb;
struct Z{int alloc,sz; unsigned long* data;};
void __gmpz_init(Z*);void __gmpz_clear(Z*);void __gmpz_set_ui(Z*,unsigned long);
int __gmpz_set_str(Z*,const char*,int);void __gmpz_add(Z*,const Z*,const Z*);
void __gmpz_mul_2exp(Z*,const Z*,unsigned long);void __gmpz_mul_ui(Z*,const Z*,unsigned long);
void __gmpz_addmul_ui(Z*,const Z*,unsigned long);
unsigned long __gmpz_sizeinbase(const Z*,int);
}
struct Int:Z{
    Int(){__gmpz_init(this);}~Int(){__gmpz_clear(this);}
    Int(const Int&)=delete;Int& operator=(const Int&)=delete;
};
int main(){
    if(sizeof(unsigned long)!=8 || __gmp_bits_per_limb!=64)throw runtime_error("64-bit GMP limbs required");
    ios::sync_with_stdio(false);
    int nr;
    while(cin>>nr){
        int width=((140+12*nr+63)/64)*64;
        vector<int> slope(nr),c(nr);
        vector<Int> val(nr);
        Int tmp,sum;
        for(int i=0;i<nr;++i){
            cin>>slope[i]>>c[i];string s;
            for(int k=0;k<=12;++k){
                cin>>s;__gmpz_set_str(&tmp,s.c_str(),10);
                __gmpz_mul_2exp(&val[i],&val[i],width);__gmpz_add(&val[i],&val[i],&tmp);
            }
        }
        int pos=0,zero=0;
        for(int j=0;j<nr;++j){
            __gmpz_set_ui(&sum,0);
            for(int k=j;k<nr;++k)__gmpz_add(&sum,&sum,&val[k]);
            if(sum.sz<0)throw runtime_error("negative Newton polynomial");
            bool nonzero=false;
            for(int m=0;m<sum.sz;++m){
                if((m+1)%(width/64)==0 && sum.data[m]>>63)throw runtime_error("negative Newton coefficient");
                nonzero|=sum.data[m]!=0;
            }
            if(nonzero)++pos;else ++zero;
            for(int k=j+1;k<nr;++k){
                int d=slope[k]-slope[j],offset=c[k]-c[j];
                if(d<0 || offset<=0 || offset+d>=4096)throw runtime_error("unordered affine rates");
                if(d==0)__gmpz_mul_ui(&val[k],&val[k],offset);
                else{
                    __gmpz_mul_ui(&tmp,&val[k],d);__gmpz_mul_2exp(&tmp,&tmp,width);
                    __gmpz_addmul_ui(&tmp,&val[k],offset);swap((Z&)tmp,(Z&)val[k]);
                }
            }
        }
        cout<<pos<<" "<<zero<<endl;
    }
}

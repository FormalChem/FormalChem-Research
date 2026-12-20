#include <cmath>

// Packed coefficients in ascending powers of x; scale already contains 2*t^3.
extern "C" void evaluate(int terms, const double* variance, const double* coeff, int count,
                         const double* u, double* values) {
    for (int j=0;j<count;++j) {
        double total=0;
        double uu=u[j]*u[j];
        for (int i=0;i<terms;++i) {
            double x=variance[i]*uu;
            if (x>1440) continue;
            const double* p=coeff+6*i;
            double polynomial=p[0]+x*(p[1]+x*(p[2]+x*(p[3]+x*(p[4]+x*p[5]))));
            total+=polynomial*std::exp(-x/2);
        }
        values[j]=u[j]*total;
    }
}

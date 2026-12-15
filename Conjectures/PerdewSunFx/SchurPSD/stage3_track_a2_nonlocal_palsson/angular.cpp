// Integrate the *positive part* over the polar angle, including one-sided
// derivatives. The Jacobian cancels the singularity, even for r_i = r_j.
#include <algorithm>
#include <cmath>

extern "C" double evaluate(int pairs, int n, const double* ijw, const double* table,
                           int n_cross, const double* cross, const double* x, double* grad) {
    const double m1 = x[0], m2 = x[1];
    double val = 0, gm1 = 0, gm2 = 0;
    for (int p = 0; p < pairs; ++p, ijw += 3, table += 3*n) {
        int i = int(ijw[0]), j = int(ijw[1]);
        const double price = x[i]+x[j];
        const double *d = table, *f = d+n, *g = f+n;
        double h = 1-price*d[0]+m1*f[0]+m2*g[0], mass = 0;
        for (int k=1; k<n; ++k) {
            double v = 1-price*d[k]+m1*f[k]+m2*g[k];
            if (h>0 || v>0) {
                // Integrals of the left and right nodal hats over {H>0}.
                double a = .5, b = .5;
                if (v<0) {
                    double s = h/(h-v);
                    b = .5*s*s; a = s-b;
                } else if (h<0) {
                    double s = v/(v-h);
                    a = .5*s*s; b = s-a;
                }
                double w = ijw[2]*(d[k]-d[k-1]);
                a *= w; b *= w;
                val += a*h+b*v;
                mass += a*d[k-1]+b*d[k];
                gm1 += a*f[k-1]+b*f[k];
                gm2 += a*g[k-1]+b*g[k];
            }
            h = v;
        }
        grad[i] -= mass;
        grad[j] -= mass;
    }
    grad[0] += gm1;
    grad[1] += gm2;
    // Distinct centers at separation c. The distance density at d is
    // d | [|r-s|,r+s] intersect [|c-d|,c+d] | / (4 r s c).
    // The length is affine on each precomputed interval. No angle grid.
    for (int p=0; p<n_cross; ++p, cross+=7) {
        int i = int(cross[0]), j = int(cross[1]);
        double price = x[i]+x[j], d0 = cross[3], d1 = cross[4];
        if (price*d0 >= 1) continue;
        double delta = (price*d1 > 1 ? 1/price : d1)-d0;
        double left = cross[5], right = left + delta*cross[6];
        double zeroth = .5*delta*(left+right);
        double first = d0*zeroth + delta*delta*(left+2*right)/6;
        val += cross[2]*(zeroth-price*first);
        grad[i] -= cross[2]*first;
        grad[j] -= cross[2]*first;
    }
    return val;
}

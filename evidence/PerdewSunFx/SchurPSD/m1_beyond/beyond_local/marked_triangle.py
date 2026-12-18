"""Single binary density mark derived from the common-triangle extension.

At three points at distances 1/s,1/s,2/s let A_i mark a_i/s in J,
L=3/5, h=1/(8L)=5/24. Then, for every genuine orbital Gram matrix,

 A_1*(A_0*p01+A_2*p12) + (h*|A_0-A_2| - L*A_0*A_2)*p02
 <= A_1 + h*(A_0+A_2).

If all three marks occur, use p01+p12<=1+sqrt(p02) and
sqrt(t)-L*t<=1/(4L)=2h. With exactly one marked endpoint the two
positive terms are at most A_1 and h. With no marked endpoint or with
an unmarked center and two marked endpoints the estimate is immediate.
Keeping the positive long-edge reward only when the unmarked endpoint
lies in the other observed ranges weakens the left side. Integration of
s^4 ds/s over translations and rotations costs (1+2h)*integral_J z^-5 dz.
The cut is a pair statistic with one positive short term and signed long
terms; its derivation requires a common third point. All coefficients
are fixed before evaluation; no SDP or LP solver is used by this class.
"""
from fractions import Fraction as F
import numpy as np
from triangle_extension import DualCut


class MarkedTriangle(DualCut):
    def __init__(self,lo='0.064',hi='0.070'):
        a,b=F(lo),F(hi)
        self.ell=2.
        # Class 2 is marked. Unclassified values earn no positive long-edge reward.
        self.edges=np.array([.001,float(a),float(b),100.])
        h=F(5,24)
        self.rational_cap=(1+2*h)*(a**-4-b**-4)/4
        self.cap=float(self.rational_cap)
        self.coefficients=[]
        self.tables=[]
        from itertools import combinations_with_replacement
        for ell in (1,2):
            coeff={}
            table=np.zeros((4,4))
            for i,j in combinations_with_replacement((1,2,3),2):
                if ell==1:
                    v=F(2) if i==j==2 else F(0)
                elif i==j==2:
                    v=-F(3,5)
                else:
                    v=h if (i==2 or j==2) else F(0)
                coeff[i,j]=v
                table[i,j]=table[j,i]=float(v)
            self.coefficients.append(coeff)
            self.tables.append(table)


def mark_bank():
    """Fixed rational intervals spanning small radii and the mixed-pair target rectangle."""
    bank=[MarkedTriangle()]
    for mid in np.geomspace(.085,1.25,18):
        for width in (.1,.22,.45,.75):
            lo=f'{mid*np.exp(-width/2):.6f}'
            hi=f'{mid*np.exp(width/2):.6f}'
            bank.append(MarkedTriangle(lo,hi))
    return bank

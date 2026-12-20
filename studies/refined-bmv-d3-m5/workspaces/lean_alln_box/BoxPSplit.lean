import BoxExpressions
namespace RefinedBMV.AllNCubic.Interior

open BoxChartFormula BoxExpr

def boxPva := alphaGap*ua.d-2*aA*ua.v
def boxPvb := BoxExpr.betaGap*ub.d-2*bA*ub.v
def boxPwb := BoxExpr.betaGap*BoxExpr.betaGap*ub.dd-4*BoxExpr.betaGap*bA*ub.d+
    (6*bA*bA+2*BoxExpr.epsilon*bA*BoxExpr.betaGap)*ub.v
def boxPmb := boxPvb+BoxExpr.betaGap*ub.v
def boxPX := BoxExpr.expRate 10 0 2 0 * (12*(BoxExpr.betaGap*ub.v*boxPva+alphaGap*ua.v*boxPmb))
def boxPM := 6*boxPmb
def boxPA := BoxExpr.expRate 10 0 2 0 * (4*(2*alphaGap*ua.v))
def boxPY := 18*(ub.v*boxPwb-boxPvb*boxPvb)

end RefinedBMV.AllNCubic.Interior

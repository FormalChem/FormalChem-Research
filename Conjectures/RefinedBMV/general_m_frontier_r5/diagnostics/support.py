"""Find a necessary order for lexicographically ordered affine knots of the dense row."""
from affine import charts, expansion
from mixed import axes_of


def audit():
    label=((0,1,2),(0,0,5))
    co,den,g=expansion(64,charts()[label])
    axes=axes_of(co)
    thresholds=[]
    for axis in axes:
        thresholds.append(max((1+(p-q)//(b-a),[a,p],[b,q]) for (a,p),(b,q) in zip(axis,axis[1:]) if a!=b))
    return dict(chart=label,coefficient_evaluation_n=64,nonzero_formal_rate_tuples_at_evaluation=len(co),
                distinct_affine_rates=list(map(len,axes)),denominators=den,removed_gains=g,
                minimum_strict_order_for_observed_knots=thresholds,
                note='A nonzero integer evaluation proves that an affine label occurs. Specialization may omit other labels.')
if __name__=='__main__':
    import json
    print(json.dumps(audit()))

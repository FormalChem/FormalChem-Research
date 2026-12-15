"""Use the math-cert venv, python -B probe.py, then python -B replay.py."""
import json
from pathlib import Path
from exact import trial,target,basis,small,medium,shared
from reference import reference,reference_d
from chandra import simple
from seams import survey
from replay import replay
from linear_ci import linear_trial,confirm
if __name__=='__main__':
    cases={'pair_product_9s7p4d':trial(shared([.5,4],[[4,5],[2,5],[0,4]]),1,10**8),
           'two_products_8s5p4d':trial(shared([.5,4],[[4,4],[2,3],[1,3]]),2,10**8),
           'chandrasekhar_4s':simple(),
           'pair_product_3s2p':trial(basis(small),1),
           'two_products_3s2p':trial(basis(small),2),
           'pair_product_4s3p2d':trial(basis(medium),1),
           'two_products_4s3p2d':trial(basis(medium),2)}
    data=dict(Z=3,N=4,unit='Hartree',target=str(target),
              recommended='pair_product_9s7p4d',trials=cases,
              convention=dict(basis='v[l,i](r) = r^n exp(-z r), entry [n,z], shells l=0,1,2',
              geminal='C(x,y) = sum_l (2l+1) P_l(unit(x).unit(y)) v_l(|x|)^T C_l v_l(|y|)',
              T='sum over [C,D] in integer_geminals of C(01)D(23) + D(01)C(23)',
              wave='spin up down up down: T(0123)-T(0321); extend by permutations with sign; zero in other spin counts',
              mass='common factor 12*(4*pi)^4 removed from mass and numerator terms',
              ci_scope='Finite selected spin-singlet pair configurations, not full CI. Products expand into ordinary STO determinants. No explicit interelectron factor.'),
              numeric_only=dict(s_p=reference(),s_p_d=reference_d()),seams=survey())
    data["linear_ci_convention"]=(
        "In T(0123), sum over all ordered pair labels (a,i,j) and (b,k,m) the product of "
        "(2a+1)P_a(01)v_ai(0)v_aj(1) and (2b+1)P_b(23)v_bk(2)v_bm(3), weighted by "
        "integer_T indexed by unique_pair_labels with i,j and k,m sorted. Same spin extension. "
        "No rank restriction. Dimension refers to numerical overlap rank. Energies are exact "
        "quotients after integer rounding, not certified minima.")
    data["linear_ci"]={"3s2p":linear_trial(basis(small)),
                       "4s3p2d":linear_trial(basis(medium)),
                       "8s5p3d":linear_trial(shared([.5,4],[[4,4],[2,3],[1,2]])),
                       "8s5p4d":linear_trial(shared([.5,4],[[4,4],[2,3],[1,3]]))}
    for name,rec in cases.items():
        if rec["passes"]:rec["expanded_tensor_replay"]=confirm(rec)
        rec['integer_replay']=replay(rec)
        print(name,'integer replay',rec['integer_replay']['agrees_fraction'])
    Path(__file__).with_name('results.json').write_text(json.dumps(data,indent=2)+'\n')

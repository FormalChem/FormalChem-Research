"""Emit the canonical row/column proof modules using the checked Taylor matrices."""
import argparse
from generate_placements import store
from generate_terms import HERE,NS
from generate_strip_obligations import join,cons

def labels(gap):
    return ('Gap',5,53,781,4,12) if gap else ('Beta',18,392,210,20,58)

def row_predicate(direction):
    if direction=='Beta':
        return '(fun K : Nat => ∀ e,InRange 22 e → ∀ L ≥ phase4aLcut K,0≤coeff univ phase4aTerm 20 4 K L e)'
    return '(fun L : Nat => ∀ e,InRange 22 e → ∀ K ≥ phase4aKcut L,0≤coeff univ phase4aTerm 20 4 K L e)'

def numerics(direction,orders,number,tag,peak,domain,official):
    proof="fixed" if official else "pilotFixed"
    count=(number+7)//8
    jet='Jets.'+direction
    produced=[]
    for first in range(0,count,4):
        upto=min(count,first+4)
        name=tag+'Part'+str(first//4)
        imports=[f'Phase4A{direction}Place{domain}']+[f'Phase4AJet{direction}K{k}' for k in orders]+[f'Phase4AJet{direction}Group{i}' for i in range(first,upto)]
        source=['open '+NS+'.Phase4A'+direction+'Strip','open Jets']
        for k in orders:
            for v in range(first,upto):
                length=min(8,number-8*v)
                source += [f'theorem {proof}{k}part{v} : CheckedRange (rowCheck {jet}.basisBank.get {jet}.snapshot{k}.get {k} {peak} row{k} place{k}) {8*v} {length} {jet}.matrixPart{v} := ⟨rfl,by decide +kernel⟩']
        store(name,imports,NS+'.Phase4AStrip.'+direction,source);produced.append(name)
    return produced

def assemble(direction,orders,number,tag,peak,domain,imports,official):
    count=(number+7)//8;jet='Jets.'+direction;pred=row_predicate(direction)
    proof='fixed' if official else 'pilotFixed'
    src=['open '+NS+'.Phase4A'+direction+'Strip','open Jets Phase4ARatio Finset']
    for k in orders:
        parts=[f'{proof}{k}part{i}' for i in range(count)]
        snapshot=f'{jet}.snapshot{k}'
        if 'v.fastCheck' in (HERE/f'Phase4AJet{direction}K{k}.lean').read_text():
            snapshot=f'(checkedSnapshots {snapshot})'
            imports.append('Phase4AJetRecurrenceSound')
        src += [f'private theorem coverage{k} : CheckedRange (rowCheck {jet}.basisBank.get {jet}.snapshot{k}.get {k} {peak} row{k} place{k}) 0 {number} {jet}.matrixGroups := '+join(parts)]
        if official:
            mode='beta' if direction=='Beta' else 'gap'
            src += [f'private theorem fixed{k}_pos : {pred} {k} :=',
                    f'  verified_{mode}_matrix targets ⟨targets_valid,targets_cover,targets_positive⟩ allAxes targets_axes {k} row{k} place{k} row{k}AxisIds stripAtlas',
                    f'    (by decide +kernel) row{k}_ok row{k}_axes place{k}_ok {jet}.basisBank {snapshot} {jet}.matrixGroups {jet}.groups_linked coverage{k}.checked']
        else:
            reverse='false' if direction=='Beta' else 'true'
            shift=20 if direction=='Beta' else 4
            src += [f'theorem fixed{k}_group_bounds : ∀ i : Fin targets.length, ∀ e, InRange 22 e → modelValue (tagControl row{k} (place{k}.tag i.val)) (row{k}.controls-1) (22*e) ≤ scale {k} {peak}*groupValue {reverse} targets[i.val] {shift} {k} e :=',
                    f'  checked_groups {reverse} {shift} {peak} (by decide +kernel) targets {k} row{k} place{k} {jet}.basisBank {snapshot} {jet}.matrixGroups {jet}.groups_linked coverage{k}.checked']
    if official:
        src += [f'def fixedOrders{domain} : List Nat := ['+','.join(map(str,orders))+']',
                f'theorem checkedOrders{domain} : ∀ k∈fixedOrders{domain},{pred} k := '+cons([f'fixed{k}_pos' for k in orders])]
        imports.append(f'Phase4A{direction}Comparisons{domain}')
        name=f'Phase4A{direction}Strip{domain}'
    else:
        name=tag+'Bounds'
    store(name,imports+[f'Phase4AJet{direction}Groups','Phase4AJetApply'],NS+'.Phase4AStrip.'+direction,src)

def run(gap,pilots):
    direction,start,stop,number,shift,peak=labels(gap)
    official=not pilots
    slices=[(sh,list(range(k,min(k+10,stop)))) for sh,k in enumerate(range(start,stop,10))] if official else [((k-start)//10,[k]) for k in pilots]
    for sh,orders in slices:
        for k in orders:
            if not start<=k<stop or not (HERE/f'Phase4AJet{direction}K{k}.lean').exists():
                raise ValueError(f'missing actual row source for {direction} {k}')
        tag=f'Phase4A{direction}Projection{sh}' if official else f'Phase4AJet{direction}Probe{orders[0]}'
        pieces=numerics(direction,orders,number,tag,peak,sh,official)
        assemble(direction,orders,number,tag,peak,sh,pieces,official)
    print(direction,len(slices),'matrix proof module groups emitted',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--gap',action='store_true')
    parser.add_argument('--pilot',nargs='*',type=int,default=[])
    args=parser.parse_args()
    run(args.gap,args.pilot)

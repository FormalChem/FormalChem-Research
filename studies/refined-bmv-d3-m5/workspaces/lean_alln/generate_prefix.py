"""Generate independent kernel proofs for consecutive Taylor orders."""
from pathlib import Path
d=Path(__file__).resolve().parent
out=d/'.olean_alln'
for lo in range(0,400,5):
    rows=range(lo,lo+5)
    m=f'BoundaryPrefix{lo:03}'
    if lo<235:
        imports=['import BoundaryPrefixData']
        proofs=[f'private theorem positive{k} : prefixRow {k} = true := by decide +kernel' for k in rows]
    else:
        imports=[f'import BoundaryRow{k}' for k in rows]
        proofs=[]
        for k in rows:
            one=['import BoundaryPrefixData','namespace RefinedBMV.AllNCubic',
                 'set_option maxRecDepth 50000','set_option maxHeartbeats 0',
                 f'theorem positive{k} : prefixRow {k} = true := by decide +kernel',
                 'end RefinedBMV.AllNCubic','']
            (out/f'BoundaryRow{k}.lean').write_text('\n'.join(one))
    src=imports+['','namespace RefinedBMV.AllNCubic','set_option maxRecDepth 50000','set_option maxHeartbeats 0','']+proofs
    src += ['',f'theorem prefix_{lo} (k : Nat) (hl : {lo} ≤ k) (hh : k < {lo+5}) : prefixRow k = true := by']
    for k in rows:src += [f'  by_cases h{k} : k = {k}',f'  · exact h{k} ▸ positive{k}']
    src+=['  omega','','end RefinedBMV.AllNCubic','']
    (out/f'{m}.lean').write_text('\n'.join(src))
def prefix_cases(lo, hi, indent):
    if hi-lo == 5:
        return [indent + f'exact prefix_{lo} k (by omega) (by omega)']
    cut = ((lo+hi)//10)*5
    lines = [indent + f'by_cases h{cut} : k < {cut}']
    for a,b in ((lo,cut),(cut,hi)):
        branch = prefix_cases(a,b,indent+'  ')
        lines.append(indent + '· ' + branch[0].lstrip())
        lines.extend(branch[1:])
    return lines

modules=[f'BoundaryPrefix{lo:03}' for lo in range(0,400,5)]
src=[f'import {m}' for m in modules]+['','namespace RefinedBMV.AllNCubic','set_option maxRecDepth 10000',
       'set_option maxHeartbeats 0',
       'theorem boundary_prefix_checked (k : Nat) (hk : k < 400) : prefixRow k = true := by']
src += prefix_cases(0,400,'  ')
src += ['', 'end RefinedBMV.AllNCubic','']
(out/'BoundaryPrefixChecks.lean').write_text('\n'.join(src))

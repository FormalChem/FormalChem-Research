"""Specialize the existing direct-tail estimates at a smaller, still valid cutoff."""
from witness import TRACK, STAGE4
s=(STAGE4/'taylor.lean.in').read_text()
out='''import M1IntTail
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Set
namespace PerdewSunSchurPSD.HermiteTaylor
open MellinInterval

'''
part=s[s.index('theorem column_leading'):s.index('abbrev Index := Fin 4')]
for theorem in ('column_leading','column_fast','direct_tail'):
    part=part.replace(theorem,theorem+'_16')
part=part.replace('64 ≤ u','16 ≤ u').replace('≤ 64)','≤ 16)')
out+=part
part=s[s.index('theorem small_floor'):s.index('theorem small_large')]
part=part.replace('small_floor','axis_floor').replace('small_bound','axis_bound')
part=part.replace('delta','axis').replace(' 64',' 16')
out+='def axis : ℝ := 1/1073741824\n\n'+part
s=(TRACK/'proto/M1IntTail.lean').read_text()
part=s[s.index('theorem scaled_tail'):s.index('end PerdewSunSchurPSD.HermiteTaylor')]
out+=part.replace('scaled_tail','scaled_tail_58').replace('64','58').replace('4096','3364')
out+='end PerdewSunSchurPSD.HermiteTaylor\n'
(TRACK/'proto/M1IntEdge.lean').write_text(out)

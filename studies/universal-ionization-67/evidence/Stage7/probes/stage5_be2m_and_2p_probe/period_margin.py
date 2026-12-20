import json,sys
from fractions import Fraction as Q
from math import ceil,floor
from pathlib import Path
sys.set_int_max_str_digits(100000)
sys.path.insert(0,'../stage3_b8_p2')
import probe_b8_p2 as b8
from one_moment import PinnedAtom
from low_z import pair_sum_upper
def read(p):return json.load(open(p+'.json'))
def go():
 ci=read('period');sto=read('sto');ext=read('exterior');dual=read('dual')
 sph=read('../be_dianion_breakthrough/low_z')['spherical_escape']
 lean=list(map(Q,['-2449/100','-1881/50','-2713/50','-7453/100','-98938119407233/1000000000000','-639/5']))
 rows={}
 for z in [10,5,6,7,8,9]:
  i=str(z);e=ext[i];n=e['N'];beta=Q(e['beta']);b=Q(e['b']);U0=lean[z-5]
  def up(s):return Q(ceil(Q(s)*10**9),10**9)
  det=up(sto[i]['energy']);best=up(ci[i]['energy']);orb=Q(e['weighted']['lower']);E=Q(e['exterior_floor'])
  def geom(k):
   r=str(n-k);g=Q(dual[r]['gamma_upper'])
   S=Q(sph[r]['two_w_over_n_upper_ceiling'])
   pts=[[Q(x) for x in p] for p in sph[r]['points']]
   assert 2*pair_sum_upper(pts)<=int(r)*S
   return dict(m=n-k,gamma_dictionary_upper=str(g),slope_dictionary_upper=str(g+k-z),slope_float=float(g+k-z),sphere_slope_upper=str(S+k-z),sphere_slope_float=float(S+k-z),sphere_rational_points=sph[r]['points'])
  data=dict(Z=z,N=n,verdict='NO-GO',lean_upper=str(U0),exact_single_zeta_Ha=sto[i]['single_zeta_Ha'],det_upper=str(det),ci_upper=str(best),beta=str(beta),constant_screen=geom(0),one_moment=geom(1),finite_terms={})
  for tag,U in [('lean',U0),('double_zeta',det),('compact_CI',best)]:
   gap=E-U;v=orb-beta*U
   row=dict(gap=str(gap),gap_Ha=float(gap),orbital_minus_beta_U=str(v),orbital_minus_beta_U_float=float(v),gap_change=str(U0-U),orbital_offset_change=str(beta*(U0-U)),offset_change_float=float(beta*(U0-U)),zero_moment_bound='-infinity',one_moment_bound='-infinity')
   if z==5:
    atom=PinnedAtom(z,n);lam=Q(7,4)
    assert atom.delta>0 and gap>0
    G=atom.geometry_lower(beta,b,gap,lam)
    row.update(one_moment_bound=str(v+G),one_moment_float=float(v+G),multiplier=str(lam),geometry=str(G))
    p2=read('../stage3_b8_p2/results')['comparisons'][1]
    A=b8.angular_rows()[:2];pair=b8.p2_coulomb_constant()[0]
    newgap=Q(p2['exterior_evidence'][0]['raw_energy_lower'])-U
    _,proposal=b8.dual_numeric(A,[b],[float(newgap)],float(beta*pair))
    params=b8.exact_dual(A,[b],[newgap],beta,pair,proposal)
    margin=Q(p2['orbital_sum_lower'])-beta*U+params['geometry_lower']
    row.update(p2=dict(margin=str(margin),margin_float=float(margin),gap=str(newgap),dual=params,source_sturm=p2))
   data['finite_terms'][tag]=row
  print(z,float(best),data['constant_screen']['slope_float'],data['one_moment']['slope_float'],row['gap_Ha'],row['offset_change_float'],row.get('p2',{}).get('margin_float'))
  rows[i]=data
 Path('margins.json').write_text(json.dumps(rows,indent=2,default=str))
if __name__=='__main__':go()

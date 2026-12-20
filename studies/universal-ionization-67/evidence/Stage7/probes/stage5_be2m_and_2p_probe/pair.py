import sys,json
from pathlib import Path
sys.path.insert(0,'../stage3_ne14_and_be2m_opt')
import be_probe
import probe_screened_bf as bf
import pair_and_ims as old
from fractions import Fraction as Q
from math import prod,floor
from radial import finite_difference,count
def inner2():
 p=old.pair(Q(1));a=list(map(Q,p['trial_coefficients']))
 def moment(j):
  return sum(x*y*old.moment(n+m,0)*prod(Q(6+n+m+i,8) for i in range(j)) for n,x in enumerate(a) for m,y in enumerate(a))
 Es=moment(1)/moment(0);var=moment(2)/moment(0)-Es**2
 E=Q(p['mean']);V=Q(p['variance_upper'])
 ims=Q(355,113)**2/200
 c=Q(1,9)+ims/6;cap=2*(Q(4,9)+ims)
 assert Es*c<cap
 v=(bf.sqrt_bounds(V)[1]+c*bf.sqrt_bounds(var)[1])**2
 lower=E-c*Es-v/(-10-cap-E)
 return lower,dict(original=p,s_mean=str(Es),s_variance=str(var),c=str(c),cap=str(cap),variance_upper=str(v),second_level_floor=str(-10-cap),lower=str(lower))
def ext2():
 ims=Q(355,113)**2/200
 setting=(0,Q(12),ims,Q(9),Q(7,4))
 spec=[];values=[]
 for l in [0,1]:
  guesses=finite_difference(2,None,l,start=6.,n=3500,levels=2-l,screening=setting)
  for j,e in enumerate(guesses):
   t=Q(floor(e*10000)-5,10000)
   while (idx:=count(2,None,l,t,lower=True,start=Q(6),subdivisions=320,screening=setting))>j:
    t-=Q(1,2000)
   spec.append([l,j,str(t),idx])
   values.extend([t]*(2+4*l))
 assert len(spec)==3
 lower=sum(sorted(values)[:4])-setting[4]**2/(2*setting[3])
 return lower,dict(setting=list(map(str,setting)),sturm=spec,lower=str(lower))
if __name__=='__main__':
 a,aa=inner2();b,bb=ext2()
 print(float(a),float(b),float(a+b))
 Path('pair.json').write_text(json.dumps(dict(inner=aa,exterior=bb,sector=str(a+b)),indent=2))

from ci import *
def run():
 D=json.load(open('sto.json'));out={}
 for z in [10,5,6,7,8,9]:
  x=list(map(Q,D[str(z)]['params']))
  S,H,G,L=cartesian(radial(z,x,True,True))
  h,g=normalized(S,H,G)
  na=2+min(3,z-4);nb=z-na
  n=len(h)
  e,ci=fci.direct_spin1.kernel(h,g,n,(na,nb),tol=1e-11,max_cycle=150)
  dets=[fci.cistring.make_strings(range(n),nelec) for nelec in [na,nb]]
  terms={}
  for id in np.argsort(abs(ci).ravel())[::-1][:120]:
   i,j=np.unravel_index(id,ci.shape)
   if abs(ci[i,j])<1e-5:break
   det=tuple(a+n*spin for spin,k in enumerate([i,j]) for a in range(n) if int(dets[spin][k])&(1<<a))
   terms[det]=ci[i,j]/sqrt(float(prod(S[i%n] for i in det)))
  scale=max(map(abs,terms.values()))
  rat={det:Q(round(v/scale*10**18),10**18) for det,v in terms.items()}
  exact=replay(S,H,G,rat)
  print(z,e,len(rat),float(exact),flush=True)
  assert float(exact)>=e-1e-7
  out[z]=dict(pyscf_eigenvalue=float(e),energy=str(exact),Ha=float(exact),determinant_count=len(rat),raw_STO_coefficients=[[list(k),str(v)] for k,v in rat.items()])
  Path('period.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()

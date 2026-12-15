"""Direct BF corrections P in a definite magnetic sector cannot lift other sectors."""
from plummer import bc, F, solve_field, BASELINE, Path,json
def caps():
 raw=json.load(open('plummer.json'))
 cl=F(raw['plummer_C'][0])
 a=F(8,5);params=((F(5547,1000),F(1671,1000)),)
 box,curv,_=bc.field_enclosure(a,'plummer',params)
 grid=bc.dyadic_nodes(65)
 boxes=[box(r) for r in grid]
 levels=solve_field(*BASELINE,size=4500,max_ell=6,levels=3)
 upper={};logs=[]
 for l in range(7):
  parts=bc.pieces(grid,boxes,curv,l,True)
  for j in range(2 if l<5 else 1):
   t=F(round(levels[l][j]*1e4),10000)+F(1,500)
   while (idx:=bc.sturm_count(parts,t,True))<=j:t+=F(1,500)
   upper[l,j]=t;logs.append([l,j,str(t),idx])
 # Dynamic programming over spin orbitals, minimizing the sum of trial thresholds.
 dp={(0,0):(F(0),[])}
 for (l,j),E in upper.items():
  if (l,j)==(0,0):continue
  for m in range(l+1):
   for s in range(2):
    for (n,M),(e,occ) in list(dp.items()):
     if n==4:continue
     if dp.get((n+1,M+m),(1000,))[0]>e+E:dp[n+1,M+m]=e+E,occ+[[l,j,m,s]]
 rows=[]
 for entry in raw['bases']:
  dim=entry['shells']
  for kind,fill in [('full',6),('paired_core',4)]:
   slots=sorted([m for l,k in enumerate(dim) for m in range(-l,l+1) for _ in range(2*k)],reverse=True)
   cap=sum(slots[:fill])
   e,M,witness=min((e,M,occ) for (n,M),(e,occ) in dp.items() if n==4 and M>cap)
   energy=2*upper[0,0]+e-cl
   print(dim,kind,M,float(energy))
   rows.append(dict(shells=dim,span=kind,max_ML=cap,witness_ML=M,other_than_1s_pair=witness,direct_BF_upper=str(energy),Ha=float(energy)))
 Path('direct_caps.json').write_text(json.dumps(dict(subdivisions=65,sturm_upper=logs,bases=rows),indent=2))
if __name__=='__main__':caps()

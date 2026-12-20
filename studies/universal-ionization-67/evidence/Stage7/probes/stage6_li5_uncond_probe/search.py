"""Compact STO search with repeated exponents and integer powers."""
from trial import *
def powers(groups):
    return [[(a+i,float(z)) for z,d in g for i in range(d)] for a,g in enumerate(groups)]
def shared(z,mask):
    return powers([list(zip(z,row)) for row in mask])
def run(z,mask,rank=1):
    ci=CI(shared(z,mask))
    e,cd,k=ci.optimize()
    if rank>1:e,cd,k=ci.optimize(rank,cd)
    return e
def tune(z,mask,rank=1,iters=25):
    best=[0]
    def evalz(x):
        zz=np.exp(x)
        e=run(zz,mask,rank)
        if e<best[0]-1e-6:
            best[0]=e
            print(np.round(zz,6),e,flush=True)
        return e*1000
    result=minimize(evalz,np.log(z),method='BFGS',options={'eps':1e-4,'maxiter':iters,'gtol':.0003})
    print(result.fun*.001,np.exp(result.x))
cases=[
([.45,1,2.9,6],[[2,1,2,1],[1,1,2,1],[0,1,1,1]]),
([.45,1,2.9,6],[[2,1,2,1],[2,1,2,1],[0,1,2,1]]),
([.42,1,2.75,6.5],[[2,2,2,1],[2,1,2,1],[0,1,2,1]]),
([.45,1,2.9,6],[[2,1,2,2],[1,2,2,2],[0,1,2,2]]),
([.5,2.8,7],[[3,3,1],[3,2,2],[1,2,2]]),
([.5,3,7],[[3,3,2],[3,3,2],[2,2,2]]),
([.6,3.8],[[4,4],[3,4],[2,3]]),
([.58,4.2],[[4,5],[4,5],[2,4]]),
([.5,2.8,6],[[3,3,1],[2,2,1],[1,1,1],[0,1,1]]),
([.32,.68,1.5,2.9,5.5,10],[[1,1,1,1,1,1],[1,1,1,1,1,1],[0,1,0,1,1,1]]),
([.32,.68,1.5,2.9,5.5,10],[[1,1,1,1,1,1],[1,1,1,1,1,1],[0,1,0,1,1,1],[0,0,0,0,1,0]])]
if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        for i,(z,mask) in enumerate(cases):
            print(i,z,[sum(r) for r in mask],run(z,mask))
    for i in sys.argv[1:]:
        print('tune',i)
        tune(*cases[int(i)])

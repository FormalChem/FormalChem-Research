"""Read-only replay of Li5 regional costs and the *coarsened* Lean radial data."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import pairwise
import sys,json,re
root=Path(__file__).resolve().parents[2]
probes=root/'probes/li5_p2_breakthrough'
lean=root/'lean/W4Ionization/LithiumDianion'
sys.path.insert(0,str(probes))
import li5_p2_radial as rad
from he4_radial import add,scale,multiply,derivative,bernstein,affine,tail,X

def radial_lean(label):
    src=(lean/f'Li5RiccatiData{label}.lean').read_text()
    def values(field):
        s=src.split('  '+field+' := ')[1]
        s=s.split(']')[0] if s.startswith('[') else s.splitlines()[0]
        return [Q(x) for x in re.findall(r'-?\d+(?:/\d+)?',s)]
    def pairs(field):
        v=values(field)
        return list(zip(v[::2],v[1::2],strict=True))
    ell,tau,alpha=(values(f)[0] for f in ('ell','tau','tailAlpha'))
    cuts=values('cuts');knots=pairs('knots');bends=dict(pairs('bends'))
    end=knots[-1][0]
    p=multiply(*[[-c,1] for c in cuts])
    pd=derivative(p);pdd=derivative(pd)
    a=[rad.BETA,0,1]; screen=rad.PROBLEM.screen
    def segment(l,h):
        x,y=l;u,v=h
        if x>=u or any(x<k<u for k in rad.KN):return False
        m=(v-y)/(u-x); b=bends.get(x,0)
        z=[y-m*x+b*x*u,m-b*(x+u),b]
        g=(screen(u)-screen(x))/(u-x)
        w=add(scale(a,-15),scale(multiply(X,a,[screen(x)-g*x-tau,g]),2),[0,0,0,-1])
        first=scale(add(pd,multiply(z,p)),2*(ell+1))
        second=add(pdd,scale(multiply(z,pd),2),multiply(add(derivative(z),multiply(z,z)),p))
        r=add(multiply(w,p,p),scale(multiply(a,a,p,add(first,multiply(X,second))),-1))
        return bool(bernstein(r,x,u,max_depth=0))
    structure=(ell>=0 and cuts==sorted(set(cuts)) and len(knots)>=2 and end>=Q(11,2)
        and knots[0]==(0,-3/(ell+1)+sum(1/c for c in cuts))
        and all(0<c<end and dict(knots)[c]==-(ell+1)/c-sum(1/(c-d) for d in cuts if c!=d) for c in cuts)
        and knots[-1][1]==(alpha-ell-1)/end-sum(1/(end-c) for c in cuts))
    return dict(ell=str(ell),tau=str(tau),cuts=list(map(str,cuts)),end=str(end),
                segments=len(knots)-1,bends=len(bends),structure=structure,
                bernstein_nonnegative=all(segment(l,h) for l,h in pairwise(knots)),
                shifted_tail_nonnegative=min(affine(tail(ell,tau,alpha,rad.PROBLEM,end),end,1))>=0)
def exterior():
    polish=json.loads((probes/'polish_li5_results.json').read_text())
    gaps=next(r for r in polish if r['label']=='m_b25_t50_b115')['gaps']
    summary=rad.verify_gaps()
    for g,out in zip(gaps,summary):
        a,b,d=map(Q,[g['a'],g['b'],g['d']]);costs=[]
        # Allow room for mollification, smooth cutoffs, and the singular vector field.
        eps=Q(1,10**8)
        for k,(lam,sigma,c) in enumerate(g['regional']):
            lam,sigma=Q(lam),Q(sigma)
            R=b if k+1==g['j'] else a
            q=3-lam*sigma*sigma-k*R/(R+b)
            scores=[q*i-rad.DVALUES[i] for i in range(6-k)]
            C=rad.regional(5,3,k,R-eps,b,lam,sigma)
            costs.append(dict(k=k,R=str(R),lam=str(lam),sigma=str(sigma),cost=c,
                              charge=str(q),maximizer=scores.index(max(scores)),buffered_cost=str(C)))
        out['regions']=costs
        out['slack']=str(Q(out['available'])-d)
        out['buffer_epsilon']=str(eps)
        ims=Q(355,113)**2/(8*(b-a-2*eps)**2) if g['j']==2 else Q(0)
        out['buffered_ims']=str(ims)
        out['buffered_slack']=str(-rad.U-max(Q(x['buffered_cost']) for x in costs)-ims-d)
    return summary
def survey():
    four={label:radial_lean(label) for label in ['S0','S1','S2','P0']}
    s0,s1,s2,p=(Q(d['tau']) for d in four.values())
    floor=min(p,s2);occ=2*s0+2*s1+floor
    ell=Q(four['P0']['ell'])
    return dict(exterior=exterior(),lean_radial=four,ell_product=str(ell*(ell+1)),occupation=str(occ),
                margin=str(occ+rad.GEOMETRY_TARGET-rad.BETA*rad.U),
                cut_moment_error=str(sum(lam/(2*d) for lam,d in zip(rad.RATE,rad.D))))
if __name__=='__main__':print(json.dumps(survey(),indent=2))

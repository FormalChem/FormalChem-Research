"""Count arithmetic in the sign expression and exact profile segments visited."""
import bisect,json,sys
from collections import Counter
from bern import W,R,F,cover,profile,read,up

def ops(name):
    ps=sorted(read(name),key=lambda p:p['box'])
    z=json.loads((W/(name+'.json')).read_text())
    fn=profile(z)
    kn=[int(F(x)*R) for x in z['knots']]
    rows=json.loads((W/(name+'.bern.json')).read_text())
    hist=Counter()
    whole=Counter()
    def segments(a,b):
        return 1+bisect.bisect_left(kn,b)-bisect.bisect_right(kn,a)
    for e in rows:
        d=e['degree']
        p=ps[e['index']]
        q=cover(p,d,fn,keep=True)
        for a,b,c,h,k,rhs,top in q['passed']:
            hist[d]+=1
            whole['profile_segments']+=segments(c,h)+segments(a*c//R,up(b*h,R))
    def sign(d):
        return dict(mul=4+8*(d-1)+d*(d+1)+(d+1)**2+d+2,
                    add_sub=8+2*(d-1)+(d+1)**2+d*(d+1)+d+1+1,sign_slots=(d+1)**2)
    n=sum(hist.values())
    for d,k in hist.items():
        for key,u in sign(d).items():whole[key]+=k*u
    s=whole['profile_segments']
    result=dict(degree_to_leaf_count=dict(hist),per_degree_sign={d:sign(d) for d in hist},
        sign_only=dict(mul=whole['mul'],add_sub=whole['add_sub'],controls=whole['sign_slots']),
        profile_segment_visits=s,profile_endpoint_evaluations=2*s,
        sign_geometry_and_profile_mul=whole['mul']+8*n+6*s,geometry_profile_div=8*n+4*s,
        sign_mul_per_leaf=whole['mul']/n,
        sign_geometry_and_profile_mul_per_leaf=(whole['mul']+8*n+6*s)/n,
        geometry_profile_div_per_leaf=(8*n+4*s)/n)
    (W/(name+'.ops.json')).write_text(json.dumps(result,allow_nan=False,indent=2)+'\n')
    print(name,result,flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:ops(name)

def stage5_hermite_ops():
    sys.path.insert(0,str(W.parent.parent/'stage5_track_5c_lean_1100/cover'))
    from high_degree import Cover,TRACK,Q
    from shard import leaves
    c=Cover(6,'1.0999')
    data=json.loads((TRACK/'cover/1.0999_d6.json').read_text())
    intervals=0
    n=0
    def points(x,y):
        return 2+bisect.bisect_left(c.e.k,y)-bisect.bisect_right(c.e.k,x)
    for p in data['panels']:
        if not p[-1]:continue
        for a,b,u,v,*_ in leaves(p,6):
            intervals+=points(u,v)+points(a*u//Q,up(b*v,Q))
            n+=1
    return dict(degree=6,leaves=n,sign_slots=49,sign_mul_per_leaf=110,
        endpoint_evaluations=intervals,sign_geometry_and_profile_mul=118*n+2*intervals,
        sign_geometry_and_profile_mul_per_leaf=118+2*intervals/n,
        geometry_profile_div=8*n+intervals,geometry_profile_div_per_leaf=8+intervals/n)

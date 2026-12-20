from compress import A,W,strict,protocol
import json,os,sys
from point_arb import Kernel,marginal_audit,audit,ctx
from lift_arb import gram_audit,sign_audit
from replay import comparison
def audit_tight(name='tight590'):
    z=strict(W/(name+'.json'))
    _,q,_=protocol(z)
    output='audit' if name=='tight590' else 'audit_'+name
    log=W/('tight590safe.log' if name=='tight590' else name+'.panels')
    with log.open() as stream:
        samples=[r.split()[1:] for r in stream if r.startswith('marginal ')]
    with ctx.workprec(192):
        K=Kernel(z)
        # audit reads a fixture relative to the Stage 5 source directory.
        start=os.getcwd()
        try:
            os.chdir(A)
            points=audit(K)
        finally:
            os.chdir(start)
        r=dict(gram=gram_audit(K),sign=sign_audit(K,q),corners=points,marginal=marginal_audit(K,samples),
               comparison=comparison(q))
    if name!='tight590': r['marginal']['source']='standard'
    (W/(output+'.json')).write_text(json.dumps(r,allow_nan=False,indent=2)+'\n')
if __name__=='__main__': audit_tight(*sys.argv[1:])

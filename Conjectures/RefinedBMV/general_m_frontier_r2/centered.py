"""Full spectral diameters up to 100 at operator norm 50, with sign-symmetric H."""
import json
import numpy as np

from continuous import evaluate
from search import matrix,spectrum,pack


def run():
    for d in (3,4,5,6,8):
        for field in (0,1):
            for psd in (0,1):
                for family in ('dense','rank_one_or_two','fourier','graded','singular'):
                    for k in range(16):
                        seed=[958711,d,field,psd,('dense','rank_one_or_two','fourier','graded','singular').index(family),k]
                        rng=np.random.default_rng(seed)
                        radius=50 if k%2==0 else rng.uniform(25,50)
                        h=spectrum(rng,d,k%8,2*radius)
                        b=matrix(rng,h,family,field,psd)
                        orders=[4,5,6,7,8] if psd else [4,6,8]
                        vals=evaluate(h,b,orders)
                        lv={}
                        if psd:
                            t,u=np.linalg.eigh(b)
                            beta=(u*np.log(np.maximum(t,1e-9)))@u.conj().T
                            bp=(u*np.maximum(t,1e-9))@u.conj().T
                            lv=evaluate(h,bp,orders,beta)
                        results={}
                        for m,(a,r,_) in vals.items():
                            v=[float(a-r)]
                            if psd:
                                l,_,j=lv[m]
                                v.append(float(l-j))
                            results[m]=v
                        row=dict(seed=seed,h_centered=(h+radius).tolist(),common_factor_log=radius,
                                 case='PSD' if psd else 'Hermitian',field='complex' if field else 'real',
                                 family=family,scaled_gaps=results)
                        if min(min(v) for v in results.values())*np.exp(radius)<-1e-9:
                            row['B']=pack(b)
                        print(json.dumps(row),flush=True)


if __name__=='__main__':
    run()

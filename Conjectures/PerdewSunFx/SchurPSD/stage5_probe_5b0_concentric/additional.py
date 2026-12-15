from angular import *
from gaunt import solve_blocks
if __name__=='__main__':
    for N,n,h,L,J,it,name in [(8,25,55,20,9,1350,'angular8'),(64,33,90,40,14,1350,'angular64'),(64,33,92,46,15,1850,'angular64wide')]:
        rec=train_ang('p0',N,n,h,L,J,it=it,rank=6)
        grid=[(46,106),(74,146)]+([(90,174)] if L==46 else [])
        rec['replay']=[dict(n=n,h=h,C=replay_ang(rec,n,h)) for n,h in grid]
        (ROOT/(name+'.json')).write_text(json.dumps(rec,allow_nan=False))
    out=[solve_blocks('p0',8,10,3,holes) for holes in (False,True)]
    (ROOT/'retry.json').write_text(json.dumps(out,allow_nan=False))

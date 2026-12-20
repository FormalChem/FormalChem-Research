"""Rotation certificates on continuous three-level spectral families."""
from ordered_gram import *
def band():
    allboxes=[]
    for k in range(2,7):
        for L,R in [(F(1,16),F(1,8)),(F(1,8),F(1,4)),(F(1,4),F(1,2)),(F(1,2),F(3,4)),(F(3,4),F(7,8)),(F(7,8),F(15,16))]:
            assert cover(6,6,k,L,R,2,allboxes)
    (HERE/'sextic_band.json').write_text(json.dumps(allboxes,separators=(',',':'))+'\n')
if __name__=='__main__':band()

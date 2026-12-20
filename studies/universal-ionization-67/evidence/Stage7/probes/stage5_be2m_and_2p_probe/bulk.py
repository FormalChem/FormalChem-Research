from bound import *
from laplace import solve
if __name__=='__main__':
 z,vals=solve(6,sz=5500,M=72,box=100)
 data=json.load(open('laplace.json'))
 data['bulk']=dict(z=z.tolist(),n=6,ims=0,values=vals)
 Path('laplace.json').write_text(json.dumps(data,indent=2))
 D={}
 for key in ['bulk','6_0']:
  D[key]=certify(key,136,384)
  Path('bulk.json').write_text(json.dumps(D,indent=2))

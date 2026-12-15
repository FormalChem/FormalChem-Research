"""Explore removal of terms from the second floating proposal, with bare hydrogenic separator. The fixed rounded rows used by run.py are in moments.py."""
from propose import *
import multi
multi.beta=-Q(5,2)
data2=[((0, 0, 0), 1.777164), ((0, 0, 1), 1.784812), ((1, 0, 0), 4.178304), ((0, 2, 0), 2.045288), ((0, 0, 2), 2.174158), ((0, 0, 0), 2.461709), ((0, 2, 1), 2.797462), ((0, 0, 4), 3.584947), ((0, 0, 1), 2.364954), ((0, 2, 2), 3.345714), ((1, 0, 2), 2.540911), ((0, 0, 3), 3.076638), ((2, 0, 3), 2.745702), ((3, 2, 0), 2.079198), ((0, 4, 1), 1.885629), ((1, 2, 1), 2.146731), ((1, 4, 0), 3.271546), ((0, 2, 3), 3.895385), ((0, 0, 2), 9.546432), ((0, 0, 5), 4.159559), ((0, 4, 1), 3.270141), ((0, 2, 1), 5.325495)]
if __name__=='__main__':
    ms,aa=zip(*data2)
    ker=kernels(ms)
    for d in [20,50,100]:
        t=evaluate(ker,ms,[Q(round(x*d),d) for x in aa],7)
        print(d,[[i,j,k,int(d*a),c] for i,j,k,a,c in t])
    jj=np.arange(len(ms));bb=np.array(aa)
    for n in range(22,15,-1):
        opts=[]
        for k in range(1,n):
            I=np.delete(jj,k); B=np.delete(bb,k)
            B,v=opt(ker,I,B,60)
            if -2e-5<v<0.01: opts.append((v,k,B))
        v,k,bb=min(opts)
        jj=np.delete(jj,k)
        bb,v=opt(ker,jj,bb,400)
        print(len(jj),v)
        if v>0: break
        print([(ms[i],round(float(x),6)) for i,x in zip(jj,bb)])

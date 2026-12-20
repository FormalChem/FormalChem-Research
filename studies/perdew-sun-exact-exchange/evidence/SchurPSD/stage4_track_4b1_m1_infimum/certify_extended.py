"""Strict complex certificate reader. No imports from the reference verifier."""
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys

PI_HI = F(31415926535897932385, 10**19)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(q):
    return f'{q.numerator}/{q.denominator}'


def parse(v):
    f = F(v)
    require(v == canonical(f), 'canonical rational')
    return f


def atan(q):
    s = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(32))
    return s, s+F(1,65*q**65)


def verify(z, binary):
    a,b = atan(5)
    c,d = atan(239)
    require(F(float.fromhex('0x1.921fb54442d18p+1')) < 16*a-4*d < 16*b-4*c <
            F(float.fromhex('0x1.921fb54442d19p+1')), 'binary pi')
    require(16*b-4*c < PI_HI, 'objective pi')
    p,y,k,h,m = [[parse(v) for v in z[s]] for s in ('p','y','knots','h','orders')]
    require(m == list(range(len(m))) and 1<=len(m)<=5 and len(k)==len(h), 'dimensions')
    alpha = parse(z['alpha'])
    data = [len(p),len(y),len(k),len(z['blocks']),len(m)-1]

    def write(q):
        require(max(abs(q.numerator),q.denominator) < 2**53, 'integer range')
        data.extend([q.numerator, q.denominator])

    for v in [alpha,*p,*y,*k,*h]:
        write(v)
    c0 = F(0)
    for b in z['blocks']:
        kind, mod, param = b['kind'],b['mod'],parse(b['parameter'])
        require(kind in ('E','Y','M') and ((mod=='base' and not param) or
                (mod[:3] in ('cos','gau') and param==F(mod[3:]) and param>0)), 'block')
        rank = len(b['factors'])
        require(len(b['imag'])==rank, 'imag rank')
        data.extend([kind, mod[:3] if mod!='base' else mod, rank])
        write(param)
        n = 1+(len(m)*len(p) if kind!='Y' else 0)+(len(y) if kind!='E' else 0)
        for row in zip(b['factors'],b['imag']):
            for part in row:
                require(len(part)==n, 'row dimension')
                c0 += parse(part[0])**2
                for value in part:
                    write(parse(value))
    require(parse(z['c0'])==c0, 'exact contact')
    moment = sum((b-a)*(x*(2*a+b)+w*(a+2*b))/6 for a,b,x,w in zip(k,k[1:],h,h[1:]))
    objective = alpha+c0+4*PI_HI*moment
    # Allow 2 ulps of the decimal ceiling for the second, 52-bit integer check.
    ceil = -((-objective*10**12)//1)
    data.append(ceil+2)
    print('exact c0',c0,'exact upper objective',objective,flush=True)
    subprocess.run([binary],input=' '.join(map(str,data)),text=True,check=True)
    print('extended continuum certified C <=',f'{ceil//10**12}.{ceil%10**12:012d}',flush=True)


def example(mixed):
    # One complex ray including m=4, with a nonzero sine through its imaginary
    # first Gaussian coefficient. Pure example also exercises the direct sign.
    zero = '0/1'
    z = dict(alpha='1/1',p=['1/4','1/1'],y=['1/2'] if mixed else [],
             orders=[f'{j}/1' for j in range(5)],
             knots=[zero,'1/1','2/1','64/1','96/1'],
             h=['1/1','1/8','1/65536','1/65536',zero])
    rows = [['1/16','-1/16']+[zero]*9]
    imag = [[zero]*11]
    b = dict(kind='E',mod='base',parameter=zero,factors=rows,imag=imag)
    if mixed:
        b['kind']='M'
        rows[0].append('-1/16')
        imag[0].append(zero)
    extra = dict(kind='E',mod='cos2',parameter='2/1',
                 factors=[['1/64']+[zero]*9+['1/2048']],
                 imag=[[zero]*6+['1/32']+[zero]*4])
    z.update(blocks=[b,extra],c0='17/4096')
    return z


if __name__ == '__main__':
    name = sys.argv[1]
    binary = '.work/verify_extended'
    if name=='prototype':
        for mixed in [True,False]:
            print('prototype mixed',mixed,flush=True)
            verify(example(mixed),binary)
    else:
        verify(json.loads(Path(name).read_text()),binary)

"""Offline cover cost measurement only. Reuse the directed reference verifier."""
import argparse
import json
import os
import re
import subprocess
from fractions import Fraction as F
from proto_prep import src, work, protocol, objective


def make_checker():
    code = (src/'verify_m1_mellin.cpp').read_text()
    # A direct real box may discharge a cell before polynomial interpolation.
    # The reference cos_pt accepts a point with a certified range reduction.
    # Use the unconditional [-1,1] bound for a whole slab instead.
    code = code.replace('th<6','th<2').replace('threads 6','threads 2')
    code = code.replace('return cos_pt(b.param*logt);',
                        'if (logt.hi-logt.lo>1e-8) return I(-1,1); return cos_pt(b.param*logt);')
    code = code.replace('a*1.25','a*1.47').replace('r0*.75,a*.15','r0*1.4,a*.32')
    code = code.replace('std::map<double,Envelope> envs;', '''std::map<double,Envelope> envs;
    std::map<std::pair<double,double>, Radial> coarse_radial;
    bool direct(Cell b) {
        I t(b.a,b.b), u(b.c,b.d);
        auto key=std::make_pair(b.a,b.b);
        auto it=coarse_radial.find(key);
        if(it==coarse_radial.end()) it=coarse_radial.emplace(key,Radial(t)).first;
        I v=it->second.eval(u);
        return (v-hmin(u)-power(t,6)*hmin(t*u)).hi<=0;
    }''')
    code = code.replace('I dt=I(b.b)-b.a,du=I(b.d)-b.c;',
                        'if(direct(b)){++direct_cells;return;} I dt=I(b.b)-b.a,du=I(b.d)-b.c;')
    code = code.replace('panels{0},accepted_panels','direct_cells{0},panels{0},accepted_panels')
    code = code.replace('<<(leaves+coarse)', '<<(leaves+coarse+direct_cells)<<" direct cells "<<direct_cells')
    subprocess.run(['g++','-x','c++','-std=c++17','-O3','-frounding-math','-ffp-contract=off',
                    '-pthread','-o',work/'cover_counter','-'],input=code,text=True,check=True,
                   env=dict(os.environ,TMPDIR=str(work)))


def dyadic(v):
    return f'{v.numerator}/{v.denominator}'


def adjust(z, floor, add_decay):
    if add_decay:
        # A separate tiny negative contact at a slower rate controls the sign
        # at infinity. The entire modified Gram matrix is then checked again.
        z['y'].insert(0,'1/10')
        for b in z['blocks']:
            if b['kind']=='Y':
                for row in b['factors']: row.insert(1,'0/1')
                if b['mod']=='base':
                    b['factors'].append(['1/16384','-1/2048']+['0/1']*(len(z['y'])-1))
        z['c0'] = dyadic(sum(F(r[0])**2 for b in z['blocks'] for r in b['factors']))
    z['h'] = [dyadic(max(F(v),F(1,2**floor))) for v in z['h'][:-1]]+['0/1']


def verify(tag, floor=30):
    z = json.loads(((src/'m1_mellin_certificate.json') if tag == "reference" else work/(tag+'.json')).read_text())
    early = {"errors":[]} if tag == "reference" else json.loads((work/(tag+'.result.json')).read_text())
    add_decay = 'unscaled Delta radial tail sign' in early['errors']
    adjust(z,floor,add_decay)
    name = f'{tag}_floor{floor}'
    (work/(name+'.json')).write_text(json.dumps(z,separators=(',',':'))+'\n')
    result = subprocess.run([work/'cover_counter'],input='\n'.join(protocol(z))+'\n',
                            text=True,capture_output=True,timeout=900)
    n,y = len(z['p']),len(z['y'])
    data = dict(name=name,widths=n,decays=y,groups=2*n+n*n+y*y,blocks=len(z['blocks']),
                knots=len(z['h']),objective=str(objective(z)),C=float(objective(z)),
                reference_exit=result.returncode,reference=result.stdout.splitlines(),
                errors=result.stderr.splitlines())
    if result.returncode==0:
        for field in ['accepted panels','evaluated panels','polynomial boxes visited',
                      'absolute-envelope leaves','direct cells','final compact-cover leaves']:
            data[field.replace(' ','_')] = int(re.search(field+r' (\d+)', result.stdout).group(1))
    print(name,data['C'],data.get('accepted_panels'),data.get('direct_cells'),data['errors'],flush=True)
    (work/(name+'.result.json')).write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('tags',nargs='+')
    parser.add_argument('--floor',type=int,default=30)
    args = parser.parse_args()
    make_checker()
    for tag in args.tags:
        verify(tag,args.floor)

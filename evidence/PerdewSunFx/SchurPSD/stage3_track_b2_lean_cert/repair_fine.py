"""Add an independent low-rate Yukawa row, then replay the full reference check."""
from fractions import Fraction as F
import os
import json
import sys
import subprocess
from proto_prep import src, here, work, objective

def reference_build():
    code = (src/'verify_m1_mellin.cpp').read_text().replace('th<6','th<2').replace('threads 6','threads 2')
    subprocess.run(['g++','-x','c++','-std=c++17','-O3','-frounding-math','-ffp-contract=off',
                    '-pthread','-o',work/'low_counter','-'],input=code,text=True,check=True,
                   env=dict(os.environ,TMPDIR=str(work)))



def repair(raw):
    z = json.loads(raw.read_text())
    z['y'].insert(0,'1/32')
    for b in z['blocks']:
        if b['kind']=='Y':
            for row in b['factors']:
                row.insert(1,'0/1')
            if b['mod']=='base':
                b['factors'].append(['1/2048','-3/16']+['0/1']*(len(z['y'])-1))
    z['c0'] = str(sum(F(row[0])**2 for b in z['blocks'] for row in b['factors']))
    return z


def verify(z, tag='12_7_0_2_b_repaired', filename='fine_12_13.json'):
    out = work/(tag+'.json')
    out.write_text(json.dumps(z,separators=(',',':'))+'\n')
    reference_build()
    p = subprocess.run([sys.executable,'-B','-u',src/'certify_m1_mellin.py',out,'--verify',work/'low_counter'],
                       text=True,capture_output=True,timeout=1000)
    result = dict(tag=out.stem,widths=len(z['p']),decays=len(z['y']),blocks=len(z['blocks']),
                  groups=2*len(z['p'])+len(z['p'])**2+len(z['y'])**2,knots=len(z['knots']),
                  ranks=[len(b['factors']) for b in z['blocks']],objective=str(objective(z)),C=float(objective(z)),
                  reference_exit=p.returncode,reference=p.stdout.splitlines(),errors=p.stderr.splitlines())
    out.with_suffix('.result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(p.stdout,p.stderr,flush=True)
    if p.returncode: return False
    (here/filename).write_text(out.read_text())
    return True



def tighten(n, trim=False):
    tag = str(n)+'_7_0_2_b'
    z = repair(work/(tag+'.json'))
    if n in (10,11):
        for b in z['blocks']:
            if b['kind']=='Y' and b['mod']=='base':
                b['factors'][-1][:2]=['1/1024','-5/16']
        z['c0']=str(sum(F(row[0])**2 for b in z['blocks'] for row in b['factors']))
    z['alpha']=str(F(z['alpha'])-F(1,2**17))
    if trim:
        def ramp(x, end, width):
            return max(0,min(1,(F(end)-x)/F(width)))
        for j,(k,h) in enumerate(zip(z["knots"],z["h"])):
            u = F(k)
            pad = F(".00023")*ramp(u,".18",".12")+F(".000007")*ramp(u,".68",".24")+F(".0000011")*ramp(u,"2",".45")
            value = F(h)-F(3,5)*pad
            q = F(round(value*2**48),2**48)
            z["h"][j] = f"{q.numerator}/{q.denominator}"
        return verify(z,tag+"_trim",f"fine_{n}_{n+1}_trim.json")
    return verify(z,tag+'_tight',f'fine_{n}_{n+1}_tight.json')


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='trim':
        for n in (10,11,12):
            print('widths',n,'certified',tighten(n,True),flush=True)
    elif len(sys.argv)>1 and sys.argv[1]=='tight':
        for n in (11,12):
            print('widths',n,'certified',tighten(n),flush=True)
    elif sys.argv[1:]==['repair']:
        if not verify(repair(work/'12_7_0_2_b.json')): raise SystemExit(1)
    elif len(sys.argv)==1:
        reference_build()
        subprocess.run([sys.executable,'-B','-u',src/'certify_m1_mellin.py',
                        here/'fine_12_13_trim.json','--verify',work/'low_counter'],check=True)
    else:
        raise SystemExit('Expected no arguments for record verification, or repair, tight or trim for search.')

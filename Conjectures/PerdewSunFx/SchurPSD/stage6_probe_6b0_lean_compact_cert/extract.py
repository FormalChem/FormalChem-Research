"""Read-only source input. Instrument a local copy for accepted DCT-I panels."""
import subprocess,os,sys
from compress import A,W,ROOT,strict,protocol
def build():
    src=(A/'verify_m1_laguerre.cpp').read_text()
    mark='            record_sample(worst);'
    code=r"""
            {
                const Grid cf=coefficients(values);
                std::cout << "panel " << accepted << std::hexfloat;
                for(double e:{b.a,b.b,b.c,b.d,rt.lo,ru,M.hi,uncertainty.hi,
                             direct.x,direct.y,direct.s,scaled.x,scaled.y,scaled.s})
                    std::cout << ' ' << e;
                for(const auto &row:cf)for(auto z:row)std::cout << ' ' << z.lo << ' ' << z.hi;
                std::cout << std::defaultfloat << '\n';
            }
"""
    if src.count(mark)!=1: raise ValueError(mark)
    (W/'extract.cpp').write_text(src.replace(mark,code+mark))
    subprocess.run(['g++','-O3','-std=c++17','-frounding-math','-fno-fast-math','-ffp-contract=off','-pthread',
                    '.work/extract.cpp','-o','.work/extract'],cwd=ROOT,check=True)

def extract(name):
    data=protocol(strict(W/(name+'.json')))[0]
    with (W/(name+'.panels')).open('w') as out:
        subprocess.run(['.work/extract','--standard'],input=data,stdout=out,cwd=ROOT,text=True,check=True)
if __name__=='__main__':
    build()
    for name in sys.argv[1:]:extract(name)

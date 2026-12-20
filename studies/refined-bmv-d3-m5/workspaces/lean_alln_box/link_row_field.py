"""Link one certified numerical field directly to a checked physical-row replay."""
from bundle_tile_rows import read_module
from emit_tile_stages import write_module
import argparse

def bind(tile,n,k,field,source,wrapper=None):
    t=tile.replace('BoxMargins','BoxTile');rec=t+'Source'+n+'Row'+str(k)
    name=(wrapper or t+'Certified'+n+str(k)+'Numbers')+field.capitalize()
    body=read_module(rec+'Numbers')[1].splitlines()
    prefix='theorem '+rec+'Numbers_'+field+' '
    i=next(i for i,line in enumerate(body) if line.startswith(prefix));stmt=[body[i]]
    while not stmt[-1].endswith(':= by'):
        i+=1;stmt.append(body[i])
    stmt[-1]=stmt[-1][:-len(':= by')]+':= '+source+'_ok'
    write_module(name,[source],stmt)
    return name

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('k',type=int);p.add_argument('field');p.add_argument('module')
    a=p.parse_args();print(bind(a.tile,a.n,a.k,a.field,a.module))

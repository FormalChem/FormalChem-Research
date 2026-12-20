"""Share the analytic imports across several already separated numerical input rows."""
import json
from pathlib import Path
from bundle_tile_rows import combine
from emit_tile_stages import SRC
from make_tile_bindings import factor

def semantic_group(tile,n,rows):
    t=tile.replace('BoxMargins','BoxTile')
    name=t+'Certified'+n+str(rows.start)+'To'+str(rows.stop-1)
    sources=[];proven={}
    for k in rows:
        raw=t+'Local'+n+'Row'+str(k);mass=t+'Upper'+n+'Row'+str(k);rec=t+'Source'+n+'Row'+str(k)
        sources.extend([raw,mass,rec])
        checked=t+'Certified'+n+str(k)+'Numbers'
        proven.update({raw+'Data':checked,mass+'Data':checked,rec+'Numbers':checked})
    combine(name,sources,proven)
    return name

def group_p(tile,first,stop,width,keep):
    t=tile.replace('BoxMargins','BoxTile')
    info=json.loads((SRC/'.olean_box'/(tile+'_planes')/'layout.json').read_text())
    cap=info['betaCap'];modules=[];groups=[];single=set(keep)
    k=0
    while k<=cap:
        if k<first or k>=stop or k in single:
            modules.append(t+'CertifiedP'+str(k));k+=1;continue
        end=min(k+width,stop)
        for a in range(k+1,end):
            if a in single:end=a;break
        if end==k+1:modules.append(t+'CertifiedP'+str(k))
        else:
            rows=range(k,end);head=semantic_group(tile,'P',rows)
            modules.append(head);groups.append((head,rows))
        k=end
    factor(tile,'P',info,modules)
    archive=SRC/'.olean_box'/'separate-physical-P-adapters';archive.mkdir(exist_ok=True)
    for _,rows in groups:
        for j in rows:
            path=SRC/(t+'CertifiedP'+str(j)+'.lean')
            if path.is_file():
                saved=archive/path.name
                if saved.is_file() and saved.read_bytes()!=path.read_bytes():
                    raise RuntimeError('existing backup differs: '+saved.name)
                path.replace(saved)
    return modules

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('first',type=int);p.add_argument('stop',type=int)
    p.add_argument('--width',type=int,default=4);p.add_argument('--keep',nargs='*',type=int,default=[])
    a=p.parse_args();print(group_p(a.tile,a.first,a.stop,a.width,a.keep))

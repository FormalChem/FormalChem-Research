"""Check rounded input rows in q intervals and assemble them by exact Horner expansion."""
import json
import pickle
from functools import lru_cache
from emit_tile_stages import SRC,write_module
from bundle_tile_rows import read_module
from make_fast_cache_axes import word

@lru_cache(maxsize=12)
def planes(tile,n):
    folder=SRC/'.olean_box'/(tile+'_planes')
    tables={}
    for kind in ('Signed','MajorJet','LowerNorm','UpperNorm'):
        with (folder/(kind+n+'.bin')).open('rb') as f:tables[kind]=pickle.load(f)
    return json.loads((folder/'layout.json').read_text()),tables


def emit(tile,n,k,span=16):
    info,table=planes(tile,n);t=tile.replace('BoxMargins','BoxTile')
    K,L,d=info['betaCap'],info['qCap'],info['degree'];w=info['widths']
    rec=t+'Source'+n+'Row'+str(k);name=t+'Certified'+n+str(k)+'Numbers';layout=name+'ColumnData'
    c=t+'Source'+n+'Config';mj=t+'Source'+n+'Major';mz=mj+'Total';charge=t+'Source'+n+'Charge'
    raw=rec+'Raw';old=2*d+1;stride=3*d+1
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0','']
    data=budget.copy()
    fields=[('Signed','Signed',w['Signed'],c,'false',None,'signed',t+'Signed'+n+'Row'+str(k)),
            ('Lower','LowerNorm',w['LowerNorm'],c,'false','(fun _ _ => 0)','norms',t+'LowerNorm'+n+'Row'+str(k)),
            ('Upper','UpperNorm',w['UpperNorm'],c,'false',charge,'norms',t+'UpperNorm'+n+'Row'+str(k)),
            ('LowerTotal','LowerNorm',0,c,'false','(fun _ _ => 0)','norms',rec+'Norm'),
            ('UpperTotal','UpperNorm',0,c,'false',charge,'norms',rec+'UpperNorm'),
            ('Kept','MajorJet',w['MajorJet'],mj,'true',None,'major',t+'MajorJet'+n+'Row'+str(k)),
            ('KeptTotal','MajorJet',0,mz,'true',None,'major',rec+'KeptMass')]
    for tag,kind,width,cfg,mode,delta,family,target in fields:
        base=f'((1 <<< {width}:Nat):Int)'
        if delta is None:base+=f'^{stride}'
        call=(f'{cfg}.roundColumn ({raw} {mode}) {k} {mode}' if delta is None else f'{cfg}.normColumn ({raw} {mode}) {k} {delta}')
        data += [f'def {name}{tag}Base : Int := {base}',f'def {name}{tag}Cell : Nat → Int := {call}']
    data += [f'theorem {name}_carry : {rec}RawMass<{c}.sourceBase/2 := by decide +kernel']
    write_module(layout,[name+'Inputs','BoxRoundColumns'],data)
    groups={'signed':[],'norms':[],'major':[]}
    starts=list(range(0,L+1,span))
    for start in starts:
        stop=min(L+1,start+span)
        parts={key:budget.copy() for key in groups}
        for tag,kind,width,cfg,mode,delta,family,target in fields:
            row=table[kind][k]
            eps=delta is None
            if eps:
                vs=[((l-start)*stride+j,row.get(l*old+j,0)) for l in range(start,stop) for j in range(d+1)]
            else:vs=[(l-start,row.get(l,0)) for l in range(start,stop)]
            val=word(width,vs) if width else hex(sum(v for _,v in vs))
            const=f'{name}{tag}Slice{start}'
            parts[family].extend([f'def {const} : Int := {val}',
                f'theorem {const}_at : boxHornerPiece {name}{tag}Base {start} {stop-start} {name}{tag}Cell={const} := by decide +kernel',''])
        for fam,body in parts.items():
            mod=name+fam.capitalize()+'Interval'+str(start);groups[fam].append(mod)
            write_module(mod,[layout],body)
    _,orig=read_module(rec+'Numbers');lines=orig.splitlines();original={}
    for i,line in enumerate(lines):
        if line.startswith('theorem '+rec+'Numbers_'):
            stmt=[line]
            while not stmt[-1].endswith(':= by'):
                i+=1;stmt.append(lines[i])
            original[line.split()[1].rsplit('_',1)[-1]]=stmt
    for fam,mods in groups.items():
        body=budget.copy();checks=[]
        for tag,_,width,cfg,mode,delta,cls,target in fields:
            if cls!=fam:continue
            base=name+tag+'Base';cell=name+tag+'Cell';theorem=name+tag+'Joined'
            body += [f'private theorem {theorem} : boxHorner {base} {L+1} {cell}={target} := by',
                f'  have h0 : boxHorner {base} 0 {cell}=0 := rfl']
            for start in starts:
                stop=min(L+1,start+span);val=name+tag+'Slice'+str(start)
                body += [f'  have h{stop} := box_horner_join {base} {cell} {start} {stop-start} _ _ h{start} {val}_at']
            body+= [f'  exact h{L+1}.trans (by decide +kernel)',''];checks.append(theorem)
        if fam=='signed':checks.insert(0,name+'_carry')
        body += [*original[fam],f"  simp only [{'box_norm_as_columns' if fam=='norms' else 'box_round_as_columns'}]",
                 '  exact ⟨'+','.join(checks)+'⟩']
        write_module(name+fam.capitalize(),['BoxRoundColumnSound',*mods],body)
    return groups

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('k',type=int)
    p.add_argument('--span',type=int,default=16)
    a=p.parse_args();print(emit(a.tile,a.n,a.k,a.span))

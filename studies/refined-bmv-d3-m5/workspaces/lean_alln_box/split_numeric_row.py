"""Keep expensive arithmetic in modules that import only integer definitions and literals."""
from functools import lru_cache
import re
from emit_tile_stages import SRC,write_module,input_rows
from make_tile_upper import columns


@lru_cache(maxsize=None)
def input_parts(tile,kind,n):
    tag=tile.replace("BoxMargins","BoxTile")+kind+n
    if not (SRC/(tag+".lean")).is_file():input_rows(tile,kind,n)
    result={}
    for path in SRC.glob(tag+"Part*.lean"):
        for k in re.findall(r"^def "+tag+r"Row(\d+) :",path.read_text(),re.M):
            result[int(k)]=path.stem
    return result

def split(tile,n,k,name,body,arrays):
    K,L,prec,_,qs,_=columns(tile,n)
    t=tile.replace("BoxMargins","BoxTile");src="boxInput"+n;S="BoxLeading18"+n+"Source"
    layout=t+"Source"+n;cfg=layout+"Config";mj=layout+"Major";mz=layout+"MajorTotal"
    loc=t+"Local"+n;lr=loc+"Row"+str(k);u=t+"Upper"+n;ur=u+"Row"+str(k)
    raw=name+"Raw";mass=name+"RawMass";num=name+"Numbers"
    parts=[input_parts(tile,kind,n)[k] for kind in arrays]
    arithmetic=["set_option maxHeartbeats 0","set_option maxRecDepth 40000",
        f"def {raw} (major : Bool) : Int := boxIndexPack (if major then {S}.terms.map BoxAxisIndex.majorSigned else {S}.terms)",
        f"  {cfg}.sourceBase (fun i => {lr}Words[i]?.getD 0) (fun i => {loc}QWords[i]?.getD 0)",
        f"def {mass} : Int := boxIndexMass {S}.terms (fun i => {lr}Masses[i]?.getD 0) (fun i => {loc}QMasses[i]?.getD 0)",""]
    if n=="P" and K<=40:
        for major in (False,True):
            mode=str(major).lower()
            g=lr+("MajorWeights" if major else "Weights")
            terms=f"({S}.terms.map BoxAxisIndex.majorSigned)" if major else S+".terms"
            support=f"(box_major_index_support _ _ {u}Q_support)" if major else u+"Q_support"
            arithmetic += [f"private theorem {name}_raw_{mode} : {raw} {mode}=boxWeightDot {len(qs)} {g} {loc}QWords :=",
                f"  box_weight_dot_eq {terms} {cfg}.sourceBase {lr}Words {loc}QWords {g} {len(qs)} {support} {g}_at",""]
    linked=["set_option maxRecDepth 40000","set_option maxHeartbeats 0",""]
    edits={f"{cfg}.groupMass {src} {k}":mass,
           f"{cfg}.makeRow {src} {k}":f"{cfg}.roundedWord ({raw} false) {k} false",
           f"{cfg}.normRow {src} {k}":f"{cfg}.normWord ({raw} false) {k}",
           f"{mj}.makeMajorRow {src} {k}":f"{mj}.roundedWord ({raw} true) {k} true",
           f"{mz}.makeMajorRow {src} {k}":f"{mz}.roundedWord ({raw} true) {k} true",
           f"boxMassUpper {src} {K} {L} {prec} {k}":f"boxAtUpperValue {ur}Groups {u}Q {len(qs)} {prec}"}
    rules={"signed":f"box_row_at_mass {lr},box_at_rounded {lr}",
           "norms":f"box_at_norm {lr}","major":f"{mj},{mz},box_at_major_rounded {lr}",
           "mass":f"{ur}_horner"}
    i=0
    while i<len(body):
        l=body[i];i+=1
        if l.startswith('def '):arithmetic.extend([l,""]);continue
        if not l.startswith('theorem '):continue
        lines=[l]
        while not lines[-1].endswith(':= by'):
            lines.append(body[i]);i+=1
        suffix=lines[0].split()[1][len(name)+1:]
        nstmt='\n'.join(lines).replace(name+'_'+suffix,num+'_'+suffix)
        for source,target in edits.items():nstmt=nstmt.replace(source,target)
        for kind in arrays:
            plane=t+kind+n
            nstmt=nstmt.replace(f"{plane}Rows[{k}]?.getD 0",f"{plane}Row{k}")
        fast=[f"  rw [{name}_raw_{'true' if suffix=='major' else 'false'}]"] if n=="P" and K<=40 and suffix!="mass" else []
        arithmetic.extend([nstmt,*fast,'  decide +kernel',''])
        linked.extend([*lines,f"  simp only [{rules[suffix]}]",f"  exact {num}_{suffix}",""])
    write_module(num,[layout+"LayoutData",lr+"Data",loc+"QValues",ur+"Data",u+"Q",
                     "BoxNumericRows",*parts],arithmetic)
    write_module(name,[num,lr,ur,"BoxNumericRowSound",*(t+z+n for z in arrays)],linked)

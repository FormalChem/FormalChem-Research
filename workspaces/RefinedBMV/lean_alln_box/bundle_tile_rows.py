"""Compose adjacent physical rows into a pure kernel replay and its soundness module."""
import re
from pathlib import Path
from emit_tile_stages import SRC,module_text,write_module,write_text_if_changed

NS="RefinedBMV.AllNCubic.Interior"

def terminal_field_proofs(source, bit_fields):
    """Separate the two kernel decisions in each signed row, preserving its public statement."""
    pattern = re.compile(
        r"^theorem (BoxTile199To279Source[GHP]Row\d+Numbers_(signed|norms|major)) : "
        r"([^\n]*(?:\n    [^\n]*){0,4}?) := by\n  decide \+kernel(?=\n|$)", re.M)

    def rewrite(match):
        name, kind, goal = match.groups()
        lemma = "box_raw_bit_norm" if kind == "norms" else "box_raw_bit_rounded"
        proof = ("by\n  simp only [" + lemma + "]\n  decide +kernel") if bit_fields else "by decide +kernel"
        if kind != "signed":
            return match[0].replace("by\n  decide +kernel", proof) if bit_fields else match[0]
        mass, word = (part.strip() for part in goal.split(" ∧\n"))
        return (f"private theorem {name}_mass : {mass} := by decide +kernel\n\n"
                f"private theorem {name}_word : {word} := {proof}\n\n"
                f"theorem {name} : {goal} := ⟨{name}_mass, {name}_word⟩")

    source, count = pattern.subn(rewrite, source)
    rows = len(re.findall(r"^theorem BoxTile199To279Source[GHP]Row\d+Numbers_signed :", source, re.M))
    if not rows or count != 3 * rows:
        raise ValueError("expected signed, norm and majorant declarations for every terminal input row")
    if bit_fields and "import BoxRawBitFields\n" not in source:
        source = "import BoxRawBitFields\n" + source
    return source

def ranges(K,n):
    size=1 if n=="P" else (2 if n=="G" or K>=149 else 4)
    return [range(i,min(i+size,K+1)) for i in range(0,K+1,size)]

def read_module(n):
    path=SRC/(n+'.lean')
    for folder in ('low-P-weighted-source-records','unbundled-source-records'):
        if path.exists():break
        path=SRC/'.olean_box'/folder/(n+'.lean')
    s=path.read_text()
    before,body=s.split('namespace '+NS+'\n',1)
    body=body.rsplit('end '+NS,1)[0].strip()
    private=re.findall(r'^private (?:theorem|def|abbrev) (\w+)',body,re.M)
    for ident in private:
        body=re.sub(r'\b'+re.escape(ident)+r'\b',n+'_'+ident,body)
    imports=[i.split()[1] for i in before.splitlines() if i.startswith("import ")]
    return imports,body

def combine(name,modules,replace=None,transform=None):
    deps=[];pieces=[]
    for m in modules:
        ns,s=read_module(m)
        deps.extend(ns)
        pieces.extend(["section",s,"end",""])
    replace=replace or {}
    filtered=[]
    for v in deps:
        v=replace.get(v,v)
        if v not in modules and v not in filtered:filtered.append(v)
    if transform is None:
        write_module(name,filtered,pieces)
    else:
        write_text_if_changed(SRC/(name+'.lean'),transform(module_text(filtered,pieces)))

def separate_numeric_fields(name,modules,write=write_module):
    # The two axis tables and all target literals are shared by the four kernel replays.
    declarations=[];deps=[];fields=[]
    for mod in modules[:-1]:
        imports,body=read_module(mod)
        deps.extend(imports);declarations.extend(["section",body,"end",""])
    imports,body=read_module(modules[-1]);deps.extend(imports)
    matches=list(re.finditer(r"^(?:private )?(?:theorem|def|abbrev) (\w+)",body,re.M))
    pre=body[:matches[0].start()].strip()
    definitions=[pre]
    for idx,m in enumerate(matches):
        end=matches[idx+1].start() if idx+1<len(matches) else len(body)
        text=body[m.start():end].strip()
        if text.startswith('theorem '+modules[-1]+'_'):
            fields.append((m[1].rsplit('_',1)[1],text))
        else:definitions.append(text.replace('private theorem ','theorem ',1) if text.startswith('private theorem ') else text)
    if len(fields)!=4:raise ValueError((name,[n for n,_ in fields]))
    base=name+'Inputs'
    write(base,[x for x in dict.fromkeys(deps) if x not in modules],declarations+definitions)
    out=[]
    for field,stmt in fields:
        n=name+field.capitalize()
        write(n,[base],[pre,stmt]);out.append(n)
    write(name,out,[])

def use_measured_row(head,t,n,k):
    sample=t+"Sample"+n+"Row"+str(k)
    canonical=t+"Source"+n+"Row"+str(k)
    if not (SRC/(sample+".lean")).exists():return False
    _,body=read_module(canonical)
    output=[f"abbrev {canonical}{suffix} : Int := {sample}{suffix}" for suffix in ("Norm","UpperNorm","KeptMass","Mass")]
    lines=body.splitlines()
    for i,line in enumerate(lines):
        if not line.startswith("theorem "+canonical+"_"):continue
        stmt=[line]
        while not stmt[-1].endswith(":= by"):
            i+=1;stmt.append(lines[i])
        target=stmt[0].split()[1].replace(canonical,sample,1)
        stmt[-1]=stmt[-1][:-len(":= by")]+":= "+target
        output.extend(["",*stmt])
    write_module(head,[sample],output)
    return True


def emit(tile,n,rows):
    t=tile.replace('BoxMargins','BoxTile')
    head=t+'Certified'+n+str(rows.start)
    if len(rows)==1 and use_measured_row(head,t,n,rows.start):return head
    pure=[];link=[]
    for k in rows:
        raw=t+'Local'+n+'Row'+str(k);mass=t+'Upper'+n+'Row'+str(k);proof=t+'Source'+n+'Row'+str(k)
        pure += [raw+'Data',mass+'Data',proof+'Numbers']
        link += [raw,mass,proof]
    layout=None
    if tile=='BoxMargins199To279':
        from terminal_inputs import layouts
        layout=layouts().get(head+'Numbers')
    if layout and layout['separate_files']:
        from terminal_inputs import configure
        configure(n,rows,layout['bit_fields'])
    elif layout:
        from flat_row_data import literal_owners
        combine(head+'Numbers',pure,replace=literal_owners(t),
                transform=lambda text: terminal_field_proofs(text,layout['bit_fields']))
    elif tile=='BoxMargins149To198High' and n=='P' and len(rows)==1:
        separate_numeric_fields(head+'Numbers',pure)
    else:combine(head+'Numbers',pure)
    combine(head,link,{m:head+'Numbers' for m in pure})
    return head

def activate(tile,info):
    from make_tile_bindings import factor
    modules=[]
    for n in "GHP":
        groups=[emit(tile,n,r) for r in ranges(info["betaCap"],n)]
        factor(tile,n,info,groups)
        modules.extend(groups)
    return modules

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('first',type=int);p.add_argument('stop',type=int)
    a=p.parse_args();print(emit(a.tile,a.n,range(a.first,a.stop)))

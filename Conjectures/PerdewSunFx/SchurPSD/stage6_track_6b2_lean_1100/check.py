"""Audit completed probes, including imported public results in each origin."""
from runner import *

def kind(name):
    return (name in {'AnchorCore','Jet2DCore','Gram6','Gram8','M1IntCore',
                     'M1IntExp','M1IntBernstein','M1IntJet','PanelTile'} or
            bool(re.fullmatch(r'T(1[AB]|2|3)(Anchors|Sign|Direct|Tile[0-9])(Data)?',name)))

def source(name):
    if name=='PanelTile':
        return T/'panel_tile_bench'/'PanelTile.lean'
    path=P/(name+'.lean')
    return path if path.exists() else W/(name+'.lean')

def check(name):
    src=source(name)
    dest=OUT/(name+'.olean')
    if not dest.exists() or dest.stat().st_mtime_ns<=src.stat().st_mtime_ns:
        raise ValueError('missing or outdated '+name)
    text=src.read_text()
    for dep in re.findall(r'^import (PerdewSunSchurPSD(?:6Cert)?\.\S+)',text,re.M):
        obj=LIB/(dep.replace('.','/')+'.olean')
        if obj.stat().st_mtime_ns>dest.stat().st_mtime_ns:
            raise ValueError('outdated dependency '+name+' '+dep)
    compact=re.sub(r'/-.*?-/|--[^\n]*',' ',text,flags=re.S)
    if re.search(r'\b(sorry|admit|native_decide|ofReduceBool|Lean\.trustCompiler|axiom|opaque|constant|unsafe|partial|run_cmd|elab|elab_rules|syntax|macro|macro_rules|implemented_by)\b|@\[\s*extern',compact):
        raise ValueError('disallowed declaration '+name)
    if len(names(src))!=len(re.findall(r'(?m)^\s*(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s',compact)):
        raise ValueError('declaration registration '+name)
    old=W/(name+'.audit.json')
    if old.exists() and old.stat().st_mtime_ns>=dest.stat().st_mtime_ns:
        reports=load(old)
    else:
        reports=audit(name,src,kind(name))
    if sum(r['checked'] for r in reports)!=len(names(src)) or not all(r['passed'] for r in reports):
        raise ValueError('audit failed '+name)
    return reports

def complete():
    return [p.stem for p in sorted(OUT.glob('*.olean'))
            if (W/(p.stem+'.json')).exists() and load(W/(p.stem+'.json'))['exit']==0]

def verify(ns,jobs=2):
    errors=[]
    with ThreadPoolExecutor(jobs) as pool:
        checks={n:pool.submit(check,n) for n in ns}
        for n,result in checks.items():
            try: result.result()
            except Exception as e: errors.append(str(e))
    if errors: raise ValueError(errors)

if __name__=='__main__':
    verify(sys.argv[1:] or complete())

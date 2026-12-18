"""Reproduce gate-only builds. The canonical Lean directory stays empty."""
from tiles import generate, wave, split_batch
from inputs import inventory,tables,compile_input
from record import *
from runner import proto

def success(results):
    failed=[r['module'] for r in results if r['exit']]
    if failed: raise ValueError(failed)

def parallel(fn,names):
    with ThreadPoolExecutor(8) as pool:
        success(list(pool.map(fn,names)))

def benchmark():
    proto()
    parallel(build,['AnchorCore',*SOUND[:2]])
    parallel(build,['Jet2DCore','SoundAnchor'])
    success([build('AssemblyProbe')])
    for tier in tiers:
        d=tiers[tier][1]
        inventory(tier)
        mods=[tier+'Anchors']
        if tier!='T1B': mods.append(tier+'Budget')
        if tier in ('T1A','T1B'):
            tables(d)
            mods.append('Gram'+str(d))
        parallel(compile_input,mods)
        generate(tier)
        success([compile_input(tier+'Sign')])
        extra=[tier+x for x in ('Tile8','Tile9','Direct')]
        if tier=='T1B':
            for n in extra: split_batch(n)
            parallel(compile_input,[n+'Data' for n in extra])
        success(wave(tier))
        parallel(compile_input,extra)
    decision()
    snapshot()
    verify(expected(),8)
    gate()

if __name__=='__main__':
    benchmark()
    subprocess.run([sys.executable,'-B',str(T/'panel_tile_bench/run.py')],check=True)
    result=run('baseline',['bash',str(T/'baseline.sh')],7200)
    write(W/'baseline.json',result)
    summarize()
    subprocess.run(['bash',str(B/'lean/verify_stage6_cert.sh'),'--after-live-baseline'],check=True)
    archive()

"""Emit candidate point proofs reusing an already materialized physical factor rectangle."""
from pathlib import Path
import json,pickle,sys
SRC=Path(__file__).resolve().parent
from merged_enclosure import emit_shards
from emit_tile_outputs import emit as emit_outputs
from make_tile_points import emit as emit_points
from emit_tile_stages import write_module

def generate(physical,canonical,cache,*,precomputed=False):
    shared=canonical.replace('BoxMargins','BoxMarginsShared')
    target=shared.replace('BoxMargins','BoxTile'); physical_tile=physical.replace('BoxMargins','BoxTile')
    old=canonical.replace('BoxMargins','BoxTile')
    layout=json.loads((SRC/'.olean_box'/(physical+'_planes')/'layout.json').read_text())
    manifest=json.loads((SRC/'.olean_box'/(canonical+'_points.json')).read_text())
    keys=[(k,l) for k,l,*_ in manifest['entries']]
    with (cache/'margins.pickle').open('rb') as data:
        yes,no=pickle.load(data)
    by={(k,l):(k,l,cs,error) for k,l,cs,error in yes}
    if len(set(keys))!=len(keys) or not all(key in by for key in keys):
        raise ValueError('candidate rectangle does not certify the full original point group')
    emit_shards(shared,layout['degree'],layout['precision'],layout['betaCap'],layout['qCap'],[by[key] for key in keys])
    for kind in ['Signed','MajorJet','LowerNorm','UpperNorm','Mass']:
        values=None
        if kind!='Signed':
            with (cache/(kind+'.pickle')).open('rb') as f:values=pickle.load(f)
        emit_outputs(shared,kind,physical=physical,scalar_values=values)
    emit_points(shared,physical=physical,columns=canonical)
    from emit_tile_outputs import restore_scalar_groups
    if precomputed:
        from emit_tile_outputs import merge_scalar_replays
        for k in sorted({k for k,l in keys} - {41}):
            merge_scalar_replays(shared,k)
    else:
        restore_scalar_groups(shared)
    body=['open Finset','noncomputable section','',f'theorem {target}_nonneg {{count : ℕ}} (term : Fin count → Term)',
          '    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →',
          '      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)',
          f'    (k l : ℕ) (h : l ∈ {old}Cols k) (e : ℝ) (he : InRange 22 e) :',
          '    0 ≤ coeff Finset.univ term 20 4 k l e := by',
          f'  apply box_point_nonneg term hrep {physical_tile} (by decide +kernel) (by decide +kernel) k l _ e he',
          f'  rw [{physical_tile}_arithmetic]',f'  exact {target}_points k l h','','end']
    write_module(target+'Proof',[physical_tile+'Proof',target+'Points'],body)
    return target+'Proof'

if __name__=='__main__':
    print(generate(sys.argv[1],sys.argv[2],Path(sys.argv[3])))

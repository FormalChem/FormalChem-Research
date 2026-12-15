"""Tie each packed signed, absolute-error and total-mass input row to its physical factor."""
import argparse
import pickle
from pathlib import Path
from emit_tile_stages import write_module
from tile_source_layout import SRC,tile_geometry


def emit(tile,n,requests,local=False,sample=False):
    requests=tuple(requests)
    kb,lb,d,w,stride,info=tile_geometry(tile,n)
    folder=SRC/".olean_box"/(tile+"_planes")
    arrays={}
    for kind in ("Signed","MajorJet","LowerNorm","UpperNorm","Mass"):
        with (folder/(kind+n+".bin")).open("rb") as f:arrays[kind]=pickle.load(f)
    t=tile.replace("BoxMargins","BoxTile")
    ww=info["widths"]
    tag=t+"Source"+n
    layout=tag+"Layout"
    c=tag+"Config"; major=tag+"Major";zero=tag+"MajorTotal";delta=tag+"Charge"
    charge="if k=0 ∧ 4≤l then 1 else 0" if n=="Q" else "1"
    config=f"⟨{kb},{lb},{d},{info['precision']},{w},{stride},{ww['Signed']},{3*d+1}⟩"
    write_module(layout+"Data",["BoxSeedRows","BoxIntegerPlane"],
        [f"def {c} : BoxSeedLayout := {config}",f"def {major} : BoxSeedLayout := {{{c} with jetWidth := {ww['MajorJet']}}}",
         f"def {zero} : BoxSeedLayout := {{{c} with jetWidth := 0}}",
         (f"def {delta} (k l : Nat) : Int := {charge}" if n=="Q" else f"def {delta} : BoxScalarTable := fun _ _ => 1")])
    if not local:
        write_module(layout,[layout+"Data","BoxNormRows","BoxMajorRows","BoxIndexUpper",t+"Index"+n],[])
    A=t+"Index"+n+"Cache";s="boxInput"+n
    if local:
        from make_tile_row_cache import emit as local_axes
        from make_tile_upper import emit as local_upper
        local_axes(tile,n,requests)
        local_upper(tile,n,requests)
    for k in requests:
        if not 0<=k<=kb:raise ValueError("beta row is outside its input rectangle")
        name=tag+"Row"+str(k);fink=f"(⟨{k}, by decide +kernel⟩ : Fin {kb+1})"
        if sample:name=t+"Sample"+n+"Row"+str(k)
        lr=t+"Local"+n+"Row"+str(k)
        lu=t+"Upper"+n+"Row"+str(k)
        mass_rule=f"box_row_at_mass {lr}" if local else f"box_cache_layout_mass {c} {s} {A} {fink}"
        signed_rule=f"box_row_at_signed {lr}" if local else f"box_cache_layout_packed {c} {s} {A} {fink}"
        def major_rule(config,w):
            return f"box_row_at_major_width {lr} {w}" if local else f"box_cache_layout_packed {config} ({s}.map BoxAtom.majorSigned) {A}.major {fink}"
        r={z:f"{t}{z}{n}Rows[{k}]?.getD 0" for z in arrays}
        tot={z:hex(sum(map(abs,ar[k].values()))) for z,ar in arrays.items()}
        body=["set_option maxRecDepth 40000","set_option maxHeartbeats 0","",
              f"theorem {name}_signed : {c}.groupMass {s} {k} < {c}.sourceBase/2 ∧",
              f"    {c}.makeRow {s} {k} = {r['Signed']} := by",
              f"  rw [{mass_rule}]","  unfold BoxSeedLayout.makeRow",
              f"  rw [{signed_rule}]","  decide +kernel","",
              f"def {name}Norm : Int := {tot['LowerNorm']}",f"def {name}UpperNorm : Int := {tot['UpperNorm']}",
              f"theorem {name}_norms : {c}.normRow {s} {k} {ww['LowerNorm']} (fun _ _ => 0) = {r['LowerNorm']} ∧",
              f"    {c}.normRow {s} {k} {ww['UpperNorm']} {delta} = {r['UpperNorm']} ∧",
              f"    {c}.normRow {s} {k} 0 (fun _ _ => 0) = {name}Norm ∧",
              f"    {c}.normRow {s} {k} 0 {delta} = {name}UpperNorm := by",
              "  unfold BoxSeedLayout.normRow",f"  rw [{signed_rule}]",
              "  decide +kernel","",f"def {name}KeptMass : Int := {tot['MajorJet']}",
              f"theorem {name}_major : {major}.makeMajorRow {s} {k} = {r['MajorJet']} ∧",
              f"    {zero}.makeMajorRow {s} {k} = {name}KeptMass := by",
              "  unfold BoxSeedLayout.makeMajorRow",
              f"  rw [{major_rule(major,ww['MajorJet'])}]",
              f"  try rw [{major_rule(zero,0)}]",
              "  decide +kernel","",f"def {name}Mass : Int := {tot['Mass']}",
              f"theorem {name}_mass : boxHorner ((1 <<< {ww['Mass']}:Nat):Int) {lb+1} (boxMassUpper {s} {kb} {lb} {info['precision']} {k}) = {r['Mass']} ∧",
              f"    boxHorner 1 {lb+1} (boxMassUpper {s} {kb} {lb} {info['precision']} {k}) = {name}Mass := by",
              f"  have E : boxMassUpper {s} {kb} {lb} {info['precision']} {k} = {A}.inputMass {info['precision']} {k} :=",
              f"    funext fun l => (box_index_upper_eq {A} {info['precision']} {k} l).symm",
              "  rw [E]","  decide +kernel"]

        if local:
            body=body[:-4]+[f"  rw [{lu}_horner ((1 <<< {ww['Mass']}:Nat):Int),{lu}_horner 1]","  decide +kernel"]
        if local:
            from split_numeric_row import split
            split(tile,n,k,name,body,arrays)
            continue
        deps=[layout]
        write_module(name,[*deps,*(t+z+n for z in arrays)],body)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("tile");p.add_argument("factor",choices=list("GHPQ"))
    p.add_argument("rows",nargs="+",type=int)
    p.add_argument("--local",action="store_true");p.add_argument("--sample",action="store_true")
    a=p.parse_args();emit(a.tile,a.factor,a.rows,a.local,a.sample)

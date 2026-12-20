"""Emit all arithmetic and physical Lean modules for one calibrated tile."""
import argparse
import json
from make_tile_planes import SRC,materialize
from emit_tile_stages import emit as emit_stages
from emit_tile_outputs import emit as emit_outputs
from make_fast_cache_axes import emit as emit_axes
from make_tile_source_rows import emit as emit_source_rows
from make_tile_bindings import factor,stage,merged
from make_tile_points import emit as emit_points
from make_box_dispatch import BANDS
from bundle_tile_rows import ranges as row_ranges, emit as bundle_rows
from configure_square_replays import configure as configure_squares

KINDS=("Signed","LowerNorm","UpperNorm","MajorJet","Mass")
SHARED_RECTANGLE="BoxMargins149To198High"
SHARED_GROUPS=("BoxMargins41To108","BoxMargins109To148","BoxMargins149To198")


def prepare(tile,section):
    if tile in SHARED_GROUPS:
        if section=="sources":
            return
        from collections import defaultdict
        from make_shared_points import generate
        from shared_enclosure import evaluate
        cache=SRC/".olean_box"/("candidate-"+SHARED_RECTANGLE+"-41-198")
        if not (cache/"margins.pickle").exists():
            folder=SRC/".olean_box"/(SHARED_RECTANGLE+"_planes")
            if not all((folder/(kind+"PSquares.bin")).exists() for kind in KINDS):
                prepare(SHARED_RECTANGLE,"products")
            by_row=defaultdict(set)
            for group in (*SHARED_GROUPS,SHARED_RECTANGLE):
                manifest=json.loads((SRC/".olean_box"/(group+"_points.json")).read_text())
                for k,l,*_ in manifest["entries"]:
                    by_row[k].add(l)
            cache.mkdir(exist_ok=True)
            evaluate(SHARED_RECTANGLE,{k:sorted(v) for k,v in sorted(by_row.items())},cache)
        return generate(SHARED_RECTANGLE,tile,cache)
    p=SRC/".olean_box"/(tile+"_planes")
    if not (p/"layout.json").is_file():materialize(tile)
    info=json.loads((p/"layout.json").read_text())
    if section in ("all","products"):
        for name in KINDS:
            emit_stages(tile,name)
            configure_squares(tile,name)
            emit_outputs(tile,name)
        if tile in (SHARED_RECTANGLE,"BoxMargins199To279"):
            from compact_square_checks import compact,wrapper_consumers
            from flat_row_data import convert
            consumers=wrapper_consumers()
            for kind in ("Signed","MajorJet"):
                for factor_name in ("G","P"):
                    compact(tile,kind,factor_name,consumers=consumers)
            convert(SRC.glob(tile.replace("BoxMargins","BoxTile")+"*.lean"))
            from flat_row_data import restore_literal_groups
            restore_literal_groups(tile.replace("BoxMargins","BoxTile"))
            from compact_square_checks import restore_square_number_groups
            restore_square_number_groups(tile.replace("BoxMargins","BoxTile"))
        emit_points(tile)
        from emit_tile_outputs import restore_scalar_groups
        restore_scalar_groups(tile)
    if section in ("all","sources"):
        for name in "GHPQ":
            emit_axes(name,tile=tile,q_only=True)
            count=1 if name=="Q" else info["betaCap"]+1
            emit_source_rows(tile,name,range(count),local=True)
            groups=None if name=="Q" else [bundle_rows(tile,name,rows) for rows in row_ranges(info["betaCap"],name)]
            factor(tile,name,info,groups)
            print("factor",name,"ready",flush=True)
    for name in KINDS:stage(tile,name,info)
    merged(tile,info)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("tile",choices=BANDS);p.add_argument("--section",choices=["all","products","sources"],default="all")
    a=p.parse_args();prepare(a.tile,a.section)

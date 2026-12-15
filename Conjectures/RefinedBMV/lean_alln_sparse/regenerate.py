"""Rebuild the sparse certificate shards in an isolated source tree."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

from generate_terms import BASE, HERE
sys.path.insert(0, str(BASE / "phase4a_design"))


def slices():
    import generate_identity_sliced
    import generate_q_chart

    # The benchmark emits both whole rows and parts. Only publish the partition
    # used by Phase4AIdentitySlices, otherwise emit_packed_links double-counts.
    with TemporaryDirectory(dir=HERE) as work:
        generate_identity_sliced.OUT = Path(work)
        generate_identity_sliced.main()
        for p in Path(work).glob("SlicedR*.lean"):
            if p.stem not in {f"SlicedR{i}" for i in range(2, 7)}:
                p.rename(HERE / p.name)
        lines = (Path(work) / "SlicedR2.lean").read_text().splitlines()
        # Row 2 uses three identities per module instead of four.
        stops = [i+1 for i, line in enumerate(lines) if line.startswith("theorem match")]
        start = 4
        imports = []
        for i, stop in enumerate(stops[2::3]):
            name = f"SlicedR2Part{i}"
            imports.append("import " + name)
            (HERE / (name + ".lean")).write_text("\n".join(lines[:4]+lines[start:stop]+lines[-1:])+"\n")
            start = stop
        (HERE / "SlicedR2.lean").write_text("\n".join(imports)+"\n")
    generate_q_chart.OUT = HERE
    generate_q_chart.main()


def matrices():
    import generate_jet_matrix as jets
    from generate_terms import interior_square, q_chart

    raw = interior_square()
    for side, poly, shift, peak, orders, direct, anchor in [
        ("Gap", raw, 4, 12, range(5, 53), [5, 52], (-2, 0, 8)),
        ("Beta", q_chart(raw), 20, 58, range(18, 392), [18, 250, 391], (0, 0, 6)),
    ]:
        reverse = side == "Gap"
        bs, ts, entries, _ = jets.coefficient_table(poly, 22, reverse)
        jets.basis_files(bs, side, shift)
        jets.groups_files(poly, bs, ts, entries, side, reverse, shift)
        for fast in (False, True):
            batch = [k for k in orders if (k not in direct) == fast]
            jets.row_files(bs, batch, side, shift, peak, fast, ts.index(anchor))


def main():
    from importlib import import_module
    for step in (
        "generate_terms", "generate_groups", "generate_rectangle", "generate_receipts",
        "emit_rectangle", "emit_windows", "emit_zero_check", "generate_chart_words",
        "generate_chart_packing", slices, "emit_packed_links", "generate_low_orders",
        "generate_rate_transform", "generate_low_partition", "generate_low_assembly",
        "generate_projection_data", "generate_strips", "generate_strip_axes",
        "generate_strip_atlas", "generate_placements", matrices, "generate_strip_obligations",
    ):
        if callable(step):
            step()
        elif step == "generate_placements":
            import_module(step).build()
        else:
            import_module(step).main()


if __name__ == "__main__":
    if (BASE / "lean_alln_master").exists():
        raise SystemExit("Use lean_alln_master/generate_all.sh to isolate the build")
    main()

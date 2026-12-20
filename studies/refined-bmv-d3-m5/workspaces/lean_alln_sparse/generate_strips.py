"""Reconstruct each fixed-axis Bernstein charge at its recorded cutoff."""
import json
import sys
from generate_terms import HERE, BASE, NS, interior_square, q_chart
sys.path.append(str(BASE/"phase4a_design"))
from generate_strip_charges import rows
from strip_row_source import ChargeRow, render


def pack(slot_bits, values):
    assert all(0 <= x < 2**slot_bits for x in values)
    return "0x"+format(sum(x << (slot_bits*j) for j,x in enumerate(values)), "x")


def render_charge(row, label, shard):
    # The first trial and endpoint modules used literal lists. Later modules
    # split the same data into named lists to cap kernel working memory.
    if shard not in ({"Beta": (0, 1, 37), "Gap": (0, 4)}[label]):
        return render(row)
    costs = ",\n".join(f"({value}, {weight})" for value, weight in row.costs)
    axes = ", ".join(f"({a},{b},{c})" for a,b,c in row.axes)
    return [f"def row{row.order} : Phase4AChargeRow := ⟨{row.cutoff},{row.bits},{row.controls},{row.leader},[",
            f"{costs}],[{axes}]⟩",
            f"theorem row{row.order}_ok : row{row.order}.check = true := by decide +kernel"]


def main():
    cert = json.loads((BASE/"phase4a_design/certificate_tight_strips.json").read_text())
    raw = interior_square()
    for label, rev, poly, first, stop, anchor, key, fixed, tail in [
        ("Beta",False,q_chart(raw),18,392,(0,0,6),"beta_strip",20,4),
        ("Gap",True,raw,5,53,(-2,0,8),"q_strip",4,20)]:
        for shard, begin in enumerate(range(first,stop,10)):
            out = ["import Phase4AStripCharges",f"namespace {NS}.Phase4A{label}Strip",
                   "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
            for k, cutoff, leader, data in rows(poly,fixed,tail,anchor,22,range(begin,min(begin+10,stop)),cert[key],rev):
                bits = max(x.bit_length() for x in leader)
                bits = max(bits, *(max(x.bit_length() for x in row) for _,_,row in data))
                width = (bits+7)//8*8
                entries = [(pack(width,cs),ratio) for _,ratio,cs in data]
                axes = [basis for basis,_,_ in data]
                out += render_charge(ChargeRow(k,cutoff,width,len(leader),pack(width,leader),entries,axes), label, shard)
            out += [f"end {NS}.Phase4A{label}Strip"]
            (HERE/f"Phase4A{label}Charges{shard}.lean").write_text("\n".join(out)+"\n")
            print(label,shard,begin,"through", min(begin+9,stop-1),flush=True)


if __name__ == "__main__":
    main()

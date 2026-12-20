"""Read and emit a canonical integer strip row without expanding its packed lanes."""
from dataclasses import dataclass
import re

@dataclass(frozen=True)
class ChargeRow:
    order: int
    cutoff: int
    bits: int
    controls: int
    leader: str
    costs: list
    axes: list

def read_rows(text):
    costs=re.compile(r'\((0x[0-9a-f]+),\s*(\d+)\)')
    axes=re.compile(r'\((-?\d+),\s*(\d+),\s*(\d+)\)')
    chunks={}
    for m in re.finditer(r'^private def row(\d+)(Costs|Axes)Part(\d+) : List .*? := \[(.*?)\]$',text,re.M):
        chunks.setdefault((int(m[1]),m[2]),[]).append((int(m[3]),m[4]))
    result=[]
    pat=r'^def row(\d+) : Phase4AChargeRow := ⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+),(.*?)⟩$'
    for m in re.finditer(pat,text,re.S|re.M):
        k,cutoff,width,n=map(int,m.groups()[:4])
        if (k,'Costs') in chunks:
            cost_text=','.join(x for _,x in sorted(chunks[k,'Costs']))
            axis_text=','.join(x for _,x in sorted(chunks[k,'Axes']))
        else:
            cost_text,axis_text=m[6].split('],[')
        pairs=[(p,int(r)) for p,r in costs.findall(cost_text)]
        labels=[tuple(map(int,a)) for a in axes.findall(axis_text)]
        if not pairs or len(pairs)!=len(labels): raise ValueError(f'incomplete strip row {k}')
        result.append(ChargeRow(k,cutoff,width,n,m[5],pairs,labels))
    return result

def render(row):
    lines=[]
    def chunks(name,kind,entries):
        names=[]
        for j in range(0,len(entries),12):
            ident=f'row{row.order}{name}Part{j}';names.append(ident)
            lines.append(f'private def {ident} : List ({kind}) := ['+','.join(entries[j:j+12])+']')
        return ' ++ ('.join(names)+')'*(len(names)-1)
    c=chunks('Costs','Nat × Nat',[f'({p}, {r})' for p,r in row.costs])
    a=chunks('Axes','Int × Nat × Nat',['('+','.join(map(str,ax))+')' for ax in row.axes])
    lines += [f'def row{row.order} : Phase4AChargeRow := ⟨{row.cutoff},{row.bits},{row.controls},{row.leader},{c},{a}⟩',
              f'theorem row{row.order}_ok : row{row.order}.check = true := by decide +kernel']
    return lines

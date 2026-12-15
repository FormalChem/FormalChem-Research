"""Repeat the signed column probe with packed 2-adic source words.
The source stride is independent of the working stride used by the kernel.
"""
from affine_probe import column, generate, exact
from lean_probe import HERE, run
import sys
import json

def compact(table,bits):
    txt,slots=generate(table,bits)
    ax=sorted(table)
    k=max(map(len,table.values()))
    width=1+max(abs(int(z)).bit_length() for v in table.values() for z in v.coeffs())
    bias=1<<(width-1)
    SHIFT=10
    if max(max(abs(i),abs(p)) for i,p in ax)>=1<<(SHIFT-1):
        raise ArithmeticError('rate field')
    stride=k*width+2*SHIFT
    head=txt[:txt.index('def amplitude')]
    tail=txt[txt.index('def checkColumn'):]
    head+=f'''def unpack (r : Int) : Nat → Nat → Int
  | 0,_ => 0
  | j+1,v => ((v % (1 <<< {width}) : Nat) : Int) - ((1 <<< {width-1} : Nat) : Int) +
      r * unpack r j (v >>> {width})
def decode (r : Int) (block size : Nat) : List Cell :=
  (List.range size).map fun i =>
    let v := block >>> ({stride}*i)
    ⟨((v % 1024 : Nat) : Int), (((v >>> 10) % 1024 : Nat) : Int)-512,
     unpack r {k} ((v >>> 20) % (1 <<< {width*k}))⟩
'''
    for h,ix in enumerate(range(0,len(ax),12)):
        block=ax[ix:ix+12]
        word=0
        for i,p in reversed(block):
            a=table[i,p]
            coeffs=sum((bias+int(a[j]))<<(width*j) for j in range(k))
            word=(word<<stride)+(coeffs<<20)+((p+512)<<10)+i
        head+=f'def data{h} (r : Int) : List Cell := decode r 0x{word:x} {len(block)}\n'
    return head+tail,dict(source_bytes=(len(ax)*stride+7)//8,work_slots=slots,
                          raw_bits=width,work_bits=bits,table_degree=k-1)

def main(l):
    table=column('311',l)
    src,rec=compact(table,1216)
    report=run([('Compressed',src)],frozen=False)
    if report['modules'][0]['exit']:raise SystemExit(1)
    report.update(**exact(table),**rec,label='311',l=l,source_utf8_bytes=len(src.encode()))
    (HERE/f'compact_{l}.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 12)

"""Exact source-data sizing. Serialize in memory only. No pivot output is stored."""
from math import prod
import json
from zlib import compress
from finite import r5
from lean_probe import HERE

def cells(row,bits):
    S=1<<256
    if S<=2*r5.source_bound(1,row):
        raise ArithmeticError('amplitude overflow')
    co,den,common=r5.expansion(S+1,row,4)
    poly={key:r5.coefficients(v,S,12) for key,v in co.items()}
    width=max(abs(z).bit_length() for a in poly.values() for z in a)+1
    bias=1<<(width-1)
    ax,ay=r5.axes_of(co)
    index=[{k:i for i,k in enumerate(a)} for a in [ax,ay]]
    # Include rates, tensor dimensions and word sizes in a little-endian header.
    head=bytes([len(ax),len(ay),width])+bits.to_bytes(2,'little')+len(poly).to_bytes(2,'little')
    head+=bytes([*den,*common])
    head+=bytes(x for i,p in ax+ay for x in (i,p+128))
    stride=16+13*width
    buf=bytearray(head)
    pending=0
    size=0
    for (i,j,p,q),v in sorted(poly.items()):
        pos=index[0][i,p]+(index[1][j,q]<<8)
        val=pos+sum((z+bias)<<(16+d*width) for d,z in enumerate(v))
        pending+=val<<size
        size+=stride
        n=size//8
        buf.extend((pending% (1<<(8*n))).to_bytes(n,'little'))
        pending>>=8*n
        size-=8*n
    if size:buf.append(pending)
    # Reconstruct every affine coefficient and both rate indices from the byte stream.
    carry=0
    size=0
    count=0
    for block in buf[len(head):]:
        carry+=block<<size
        size+=8
        if size<stride:continue
        i,p=ax[carry&255]
        j,q=ay[(carry>>8)&255]
        v=[((carry>>(16+d*width))%(2*bias))-bias for d in range(13)]
        if poly.pop((i,j,p,q))!=v:raise ArithmeticError('decoding')
        carry>>=stride
        size-=stride
        count+=1
    if poly or carry or count!=len(co):
        raise ArithmeticError('truncated source')
    return bytes(buf), dict(signed_bits=width,header_bytes=len(head),packed_bytes=len(buf),
                             decoded_cells=count,zlib9_bytes=len(compress(buf,9)))

def encode():
    data=json.loads((HERE/'uniform_1.json').read_text())
    rows={}
    terms={}
    slots=set()
    for (name,row),ref in zip(r5.certificate_rows(),data,strict=True):
        if ref['name']!=name or ref['status']!='passed':raise ArithmeticError(name)
        _,rows[name]=cells(row,ref['bits'])
        for p,_ in row:
            terms[p]=[(c,ss) for (q,ss),c in r5.border().items() if q==p]
            slots.update(s for c,ss in terms[p] for s in ss)
    tag=lambda x:''.join(map(str,x))
    # Tiny declarative recipe. Exponents are in (01,02,12) order. The
    # verifier must derive this list from det and each slot from h_n.
    recipe=dict(start=1,gain_step=4,edges=r5.EDGES,
        rows=[[[tag(p),c] for p,c in row] for _,row in r5.certificate_rows()],
        bits=[r['bits'] for r in data],circuits=r5.circuit_data(),
        determinant={tag(k):[[c,*map(tag,ss)] for c,ss in terms[k]] for k in sorted(terms)},
        poles={tag(s):list(r5.pole_data(s)) for s in sorted(slots)})
    encoded=(json.dumps(recipe,separators=(',',':'))+'\n').encode()
    report=dict(recipe_bytes=len(encoded),determinant_products=sum(map(len,terms.values())),
                distinct_slots=len(slots),raw_terms=sum(len(r5.local(s)[0]) for s in slots),
                total={k:sum(r[k] for r in rows.values()) for k in
                       ('decoded_cells','packed_bytes','zlib9_bytes','header_bytes')},rows=rows)
    (HERE/'recipe.json').write_bytes(encoded)
    (HERE/'payload.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k!='rows'})
if __name__=='__main__':
    encode()

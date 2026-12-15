"""One complete numerical box replay from the frozen sparse coefficient table."""
from collections import defaultdict
from kernel_samples import OUT, tc, interior_square

NAMESPACE='RefinedBMV.AllNCubic.UniformProbe'

def literal(x):
    return ('-' if x<0 else '')+hex(abs(int(x)))

def unit(module,imports,body):
    (OUT/(module+'.lean')).write_text('\n'.join('import '+m for m in imports)+
        f'\nnamespace {NAMESPACE}\nset_option maxHeartbeats 0\nset_option maxRecDepth 8000\n'+
        '\n'.join(body)+f'\nend {NAMESPACE}\n')

def main():
    b,q,entries,d=tc.coefficient_table(interior_square(),36)
    pair=(18,13)
    jets=[next(tc.axis_jets(basis,shift,36,[order],32,2**192))
          for basis,shift,order in zip((b,q),(21,4),pair)]
    totalmass=sum(sum(map(abs,c)) for c in entries.values())
    p=tc.Packing(max(j.mass for j in jets[0])*totalmass*max(j.mass for j in jets[1]))
    body=[f'def boxRadix : Nat := {literal(p.radix)}']
    checks=[]; parts=[]
    for name,axis,js,order,shift in zip(('b','q'),(b,q),jets,pair,(21,4)):
        max_rate=max(3*shift+term[0] for term in axis)
        for i,(a,j) in enumerate(zip(axis,js,strict=True)):
            label=f'box_{name}{i}'
            body.append(f'def {label} : PackedJet := ⟨'+','.join(literal(v) for v in (p.pack(j.coefficients),j.mass,j.error))+'⟩')
            checks.append(f'(axisJet {order} {shift} {max_rate} boxRadix ⟨'+','.join(map(str,a))+f'⟩ == {label})')
    body.append('theorem boxRadix_pos : 0 < boxRadix := by decide +kernel')
    unit('BoxJetInputs',['BoxKernelProbe'],body)
    for off in range(0,len(checks),32):
        j=off//32; part=f'BoxJetCheck{j}';parts.append(part)
        unit(part,['BoxJetInputs'],['set_option profiler true in',f'theorem jetCheck{j} : ('+' && '.join(checks[off:off+32])+') = true := by decide +kernel'])
    table=sorted(entries.items())
    all_values=[]; rows=[]
    # Each contribution is recomputed in the kernel from its signed power coefficients.
    # Include the packed polynomial and both rounding-error products in every subtotal.
    for off in range(0,len(table),256):
        j=off//256
        vals=[]; terms=[]; module=f'BoxContraction{j}';rows.append(module)
        for (i,k),cs in table[off:off+256]:
            bj,qj=jets[0][i],jets[1][k]
            vals.append((p.pack(bj.coefficients)*p.pack(cs)*p.pack(qj.coefficients),
                         (bj.error*qj.mass+bj.mass*qj.error)*sum(map(abs,cs))))
            while cs and cs[-1]==0:cs=cs[:-1]
            terms.append(f'contract boxRadix box_b{i} box_q{k} ['+','.join(literal(v) for v in cs)+']')
        value=(sum(x[0] for x in vals),sum(x[1] for x in vals))
        all_values.append(value)
        unit(module,['BoxJetInputs'],[f'noncomputable def boxPart{j} := totalPairs ['+',\n'.join(terms)+']','set_option profiler true in',
             f'theorem boxPart{j}_eq : boxPart{j} = ('+','.join(literal(v) for v in value)+') := by decide +kernel'])
    value=tuple(map(sum,zip(*all_values,strict=True)))
    coefficients=p.unpack(value[0],2*32+d+1)
    assert p.pack(coefficients)==value[0]
    assert tc.power_bounds(coefficients)[0]>value[1]
    unit('BoxFullSample',parts+rows,[
        'private noncomputable def result := totalPairs ['+','.join('boxPart'+str(j) for j in range(len(rows)))+']',
        'private def output : List Int := ['+','.join(literal(v) for v in coefficients)+']',
        'theorem boxFullSample : result.1 = pack boxRadix output ∧ result.2 < output.head! + (output.tail.map (min 0)).sum := by',
        '  unfold result','  rw ['+','.join(f'boxPart{j}_eq' for j in range(len(rows)))+']','  decide +kernel'])
    print('jets',len(checks),'coefficient vectors',len(entries),'pair',pair,'radix bits',p.bits,flush=True)

if __name__=='__main__':main()

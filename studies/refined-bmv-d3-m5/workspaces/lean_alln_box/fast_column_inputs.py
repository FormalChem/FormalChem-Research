"""Validate a packed signed row once and derive its exact scalar norm fields."""
import argparse
import re
from math import factorial
from emit_tile_stages import SRC,has_source_record,write_module
from bundle_tile_rows import read_module
from norm_from_word import emit as emit_norm

def linear_round(text, record, k, mode):
    flag='true' if mode=='Major' else 'false'
    at=record+'Column'+mode+'At_checked'
    args=f'({record}Raw {flag}) {k} {flag}'
    words=record+'Grid'+mode+'Words'
    pattern=r'box_material_round (\w+) '+re.escape(args+' _ '+at)
    result,count=re.subn(pattern,lambda m:f'box_array_round_linear {m[1]} {args} {words} (by decide +kernel) {at}',text)
    if not count:
        raise ValueError(('missing physical column contraction',record,mode))
    return result

def stream_signed_round(text,record,k):
    """Use a constant source radix and advance the exact denominator once per epsilon lane."""
    if 'box_array_round_linear ' not in text:
        text=linear_round(text,record,k,'Signed')
    at=record+'ColumnSignedAt_checked'
    pattern=r'(box_array_round_linear [^\n\]]+ '+re.escape(at)+r')\]'
    result,count=re.subn(pattern,r'\1,box_list_stream_round]',text)
    if count!=1:raise ValueError(('expected one checked signed row',record))
    return result

def bit_signed_round(text):
    old=',box_list_stream_round]'
    if text.count(old)!=1:raise ValueError('expected one streaming rounding proof')
    return text.replace(old,',box_list_stream_round,box_stream_bit_round]')

def masked_major_round(text,record):
    ending=record+'ColumnMajorAt_checked]'
    if text.count(ending)!=1 or text.count('box_array_round_linear ')!=1:
        raise ValueError(('expected one checked majorant word',record))
    return text.replace(ending,record+'ColumnMajorAt_checked,box_list_masked_round]')

def emit(tile,n,k,activate=True,packed=None,*,signed=None,masked=None,bit_norm=None,packed_total=True):
    t=tile.replace('BoxMargins','BoxTile');c=t+'Source'+n+'Config';rec=t+'Source'+n+'Row'+str(k)
    head=packed or t+'Certified'+n+str(k)+'Numbers'
    conf=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    K,L,d,p,w,st,vw,jst=map(int,re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',conf)[1].split(','))
    checked_width=vw
    for l in range(L+1):
        lhs=(1<<(w+p))*K**k*L**l
        scale=factorial(K)*factorial(L)*63**k*12**l
        while lhs >= (1<<(checked_width-1))*scale:
            checked_width+=8
    norm_options={}
    if checked_width!=vw:
        from column_replays import planes
        from make_fast_cache_axes import word
        _,table=planes(tile,n)
        row=table['Signed'][k]
        wide=rec+'Wide';wide_cfg=wide+'Config';wide_word=wide+'Word';wide_check=wide+'Checked'
        entries=((l*jst+j,row.get(l*(2*d+1)+j,0)) for l in range(L+1) for j in range(d+1))
        write_module(wide+'Data',[t+'Source'+n+'LayoutData','BoxRowLiteral','BoxRoundedNormData'],[
            f'def {wide_cfg} : BoxSeedLayout := {{{c} with jetWidth := {checked_width}}}',
            f'def {wide_word} : Int := '+word(checked_width,entries),
            f'theorem {wide}Fits : {wide_cfg}.roundFits {k} := by decide +kernel'])
        norm_options=dict(checked_cfg=wide_cfg,checked_width=checked_width,checked_word=wide_word,
                          checked_part=wide+'Data',checked_term=wide_check)
    spec=read_module(rec+'Numbers')[1].splitlines();stmts={}
    for i,line in enumerate(spec):
        if not line.startswith('theorem '+rec+'Numbers_'):continue
        v=[line]
        while not v[-1].endswith(':= by'):i+=1;v.append(spec[i])
        stmts[line.split()[1].rsplit('_',1)[-1]]=v
    budget=['set_option maxHeartbeats 0','set_option maxRecDepth 50000']
    fields={}
    for mode in ('Signed','Major'):
        major=mode=='Major';m='true' if major else 'false';raw=f'({rec}Raw {m})';a=rec+'Grid'+mode
        words=a+'Words';z=rec+'Column'+mode;col=z+'At';cell=z+'Small';field=mode.lower()
        write_module(col,[a+'Bound',a+'Pack','BoxColumnWords'],[*budget,
            f'def {cell} (l : Nat) : Int := {words}[l]?.getD 0 % ((2:Int)^({w}*{d+1}))',
            f'theorem {col}_checked (l : Nat) (hl : l<{L+1}) : {c}.sourceColumn {raw} l={cell} l :=',
            f'  box_word_columns_read {c} {raw} {words} (by decide +kernel) (by decide +kernel) {a}Bound_ok {a}Pack_ok l hl'])
        decl=stmts[field].copy();decl[0]=decl[0].replace(rec+'Numbers_'+field,z+'_ok')
        imports=[col]
        body=budget+decl
        if major:
            from major_total import proofs
            direct,total=proofs(tile,n,k)
            if not packed_total:total=None
            if total is not None:imports.append('BoxPackedTotal')
            body.extend(total if total is not None else direct)
        elif norm_options:
            imports.extend([wide+'Data','BoxRepackWord'])
            body=budget+[f'theorem {wide_check} : {wide_cfg}.roundedWord {raw} {k} false={wide_word} := by',
                f'  rw [box_material_round {wide_cfg} {raw} {k} false _ {col}_checked]',
                '  decide +kernel',*decl,'  refine ⟨by decide +kernel,?_⟩',
                f'  change ({{{wide_cfg} with jetWidth := {vw}}} : BoxSeedLayout).roundedWord {raw} {k} false = _',
                f'  rw [box_repack_checked_word {wide_cfg} {vw} {raw} {wide_word} {k} (by decide +kernel) (by decide +kernel) {wide}Fits {wide_check}]',
                '  decide +kernel']
        else:body+=['  refine ⟨by decide +kernel,?_⟩',f'  rw [box_material_round {c} {raw} {k} false _ {col}_checked]','  decide +kernel']
        if tile=='BoxMargins149To198High' and mode=='Signed' and signed!='direct':
            calculation=(linear_round('\n'.join(body),rec,k,mode) if signed=='linear' else stream_signed_round('\n'.join(body),rec,k))
            use_bits=signed=='bit' if signed is not None else has_source_record(SRC,'arithmetic-stream-column-sources',z+'.lean')
            body=(bit_signed_round(calculation) if use_bits else calculation).splitlines()
            imports.append('BoxBitStream' if use_bits else 'BoxListColumns' if signed=='linear' else 'BoxStreamingColumn')
        elif tile=='BoxMargins149To198High' and major and k<192:
            calculation=linear_round('\n'.join(body),rec,k,mode)
            use_mask=masked if masked is not None else has_source_record(SRC,'division-major-column-sources',z+'.lean')
            body=(masked_major_round(calculation,rec) if use_mask else calculation).splitlines()
            imports.append('BoxMaskedColumns' if use_mask else 'BoxListColumns')
        write_module(z,imports,body);fields[field]=z
    fields['norms']=emit_norm(tile,n,k,rec,fields['signed'],fields['signed']+'_ok',use_bits=bit_norm,**norm_options)
    if activate:
        path=SRC/(head+'.lean');folder=SRC/'.olean_box'/'full-grid-input-bindings';folder.mkdir(exist_ok=True)
        if not (folder/path.name).is_file():(folder/path.name).write_bytes(path.read_bytes())
        body=budget.copy()
        for field in ('signed','norms','major'):
            decl=stmts[field].copy();decl[-1]=decl[-1][:-len(':= by')]+':= '+fields[field]+'_ok'
            body+=decl+['']
        write_module(head,[*fields.values(),head+'Mass'],body)
    return fields

def combine_headers(tile,n,k,*,bit_norm=None):
    """Reuse each proof's only local header in the module which consumes it."""
    from bundle_tile_rows import combine
    rec=tile.replace('BoxMargins','BoxTile')+'Source'+n+'Row'+str(k)
    pairs=[(rec+'Column'+z,rec+'Column'+z+'At') for z in ('Signed','Major')]
    pairs.append((rec+'NormFromWordChecks',rec+'NormFromWordData'))
    archive=SRC/'.olean_box'/'separate-word-proof-headers';archive.mkdir(exist_ok=True)
    for root,part in pairs:
        f=SRC/(part+'.lean')
        if not f.is_file():continue
        combined=SRC/(root+'.lean')
        if ('import '+part+'\n') not in combined.read_text():continue
        saved=archive/combined.name
        if not saved.exists():saved.write_bytes(combined.read_bytes())
        replace={}
        if part==rec+'NormFromWordData' and (bit_norm if bit_norm is not None else has_source_record(SRC,'division-norm-column-sources',combined.name)):
            replace['BoxRoundedNormData']='BoxBitNorm'
        combine(root,[part,root],replace)
        dest=archive/f.name
        if dest.exists() and dest.read_bytes()!=f.read_bytes():raise ValueError(part)
        f.replace(dest)
    if (SRC/(rec+'GridWordsChecked.lean')).is_file() and (SRC/(rec+'GridSignedData.lean')).is_file():
        from compact_input_checks import grid_dependencies,group_grid_columns
        group_grid_columns(rec,n,grid_dependencies())


def configure_group(tile,n,rows,*,options=None):
    """Use the same physical output signature for a whole G or H source bundle."""
    from bundle_tile_rows import separate_numeric_fields,use_measured_row
    from make_raw_word_cache import fixture
    from tile_source_layout import tile_geometry
    t=tile.replace('BoxMargins','BoxTile');head=t+'Certified'+n+str(rows.start)
    if len(rows)==1 and use_measured_row(head,t,n,rows.start):return head
    source=SRC/(head+'Numbers.lean')
    previous=SRC/'.olean_box'/'original-numerical-input-groups';previous.mkdir(exist_ok=True)
    if source.is_file() and not (previous/source.name).exists():
        (previous/source.name).write_bytes(source.read_bytes())
    K,L,d,w,stride,cfg=tile_geometry(tile,n)
    modules=[]
    archive=SRC/'.olean_box'/'previous-column-field-checks';archive.mkdir(exist_ok=True)
    for k in rows:
        raw=t+'Local'+n+'Row'+str(k);upper=t+'Upper'+n+'Row'+str(k);rec=t+'Source'+n+'Row'+str(k)
        packed=head+'Numbers' if len(rows)==1 else t+'Column'+n+'Row'+str(k)+'Numbers'
        separate_numeric_fields(packed,[raw+'Data',upper+'Data',rec+'Numbers'])
        bits,full=fixture(tile,n,k)
        if bits!=w:raise ValueError('source radix differs')
        for major,mode in enumerate(('Signed','Major')):
            z=rec+'Grid'+mode;words=z+'Words';data=z+'Data'
            cells=[[0]*stride for _ in range(L+1)]
            for item in filter(None,full[major].split(',')):
                pos,v=map(int,item.split(':'));l,j=divmod(pos,stride);cells[l][j]=v
            body=[f'def {z}WordAt{i} : Int := boxBiasedColumn {w} "'+','.join(map(str,cs))+'"' for i,cs in enumerate(cells)]
            body+=[f'def {words} : Array Int := #['+','.join(z+'WordAt'+str(i) for i in range(L+1))+']']
            write_module(data,['BoxBiasedColumnLiteral'],body)
            opts=['set_option maxRecDepth 50000','set_option maxHeartbeats 0']
            write_module(z+'Bound',[data,'BoxRawGridData'],opts+[
                f'theorem {z}Bound_ok : ∀ v ∈ {words}.toList, 0≤v ∧ v<(2:Int)^({w}*{stride}) := by decide +kernel'])
            m='true' if major else 'false'
            write_module(z+'Pack',[data,packed+'Inputs','BoxRawGridData'],opts+[
                f'theorem {z}Pack_ok : {rec}Raw {m}+boxLaneBias {w} ({stride}*{L+1})=boxShiftedColumns ({w}*{stride}) {words} := by decide +kernel'])
        emit(tile,n,k,packed=packed,**(options(n,k) if options else {}))
        for field in ('Signed','Norms','Major'):
            old=SRC/(packed+field+'.lean');dst=archive/old.name
            if dst.exists() and dst.read_bytes()!=old.read_bytes():raise ValueError('different saved field '+field)
            old.replace(dst)
        modules.append(packed)
    if len(rows)>1:write_module(head+'Numbers',modules,[])
    return head


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('k',type=int)
    p.add_argument('--independent',action='store_true');p.add_argument('--group-stop',type=int)
    a=p.parse_args()
    if a.group_stop is None:print(emit(a.tile,a.factor,a.k,not a.independent))
    else:print(configure_group(a.tile,a.factor,range(a.k,a.group_stop)))

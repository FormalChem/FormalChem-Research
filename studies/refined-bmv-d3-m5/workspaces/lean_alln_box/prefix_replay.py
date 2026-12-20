"""Restrict the final F1 convolution to the q prefix required by an output row."""
import json
from emit_tile_stages import SRC,find_source_record,has_source_record,write_module,module_text


def emit(tile,kind,k,columns=None,source=None,output=None,source_text=None):
    base=tile.replace('BoxMargins','BoxTile')
    tag=base+kind
    source=source or tag+'Replay'+str(k)
    out=output or source+'Prefix'
    if kind not in ('Signed','MajorJet'):raise ValueError(kind)
    info=json.loads((SRC/'.olean_box'/(tile+'_planes')/'layout.json').read_text())
    d,w,L=info['degree'],info['widths'][kind],info['qCap']
    stride=3*d+1
    if columns is None:
        items=json.loads((SRC/'.olean_box'/(tile+'_points.json')).read_text())['entries']
        columns=[l for i,l,*_ in items if i==k]
    n=len(columns);slots=stride*(L+1);short=stride*(max(columns)+1)
    original=source_text if source_text is not None else (SRC/(source+'.lean')).read_text()
    head,txt=original.split('namespace RefinedBMV.AllNCubic.Interior',1)
    txt=txt.rsplit('end RefinedBMV.AllNCubic.Interior',1)[0].strip()
    imports=[line.split()[1] for line in head.splitlines() if line.startswith('import ')]
    defs,proof=txt.split('theorem '+source+'_checked :',1)
    goal=proof.split(' := by',1)[0]
    defs=defs.replace(source,out);goal=goal.replace(source,out)
    arrs=' '.join(tag+i+'Rows' for i in ('GSquare','H','PSquare','Q'))
    flag='true' if kind=='Signed' else 'false'
    shortm=f'((1 <<< {w*short}:Nat):Int)'
    largem=f'((1 <<< {w*slots}:Nat):Int)'
    word=out+'Word'; bounds=out+'InRange';numbers=out+'Numbers'
    args=out+'Payload' if kind=='Signed' else out+'Cols'
    val=f'({args}[i.val]?.getD default).1' if kind=='Signed' else f'({args}[i.val]?.getD 0)'
    local=goal.replace('('+tag+'Output '+str(k)+')',word)
    if local==goal:raise ValueError('no physical output in goal')
    code=[defs,'',f'def {word} : Int := boxPrefixF1 {shortm} {arrs} {k} {flag}',
          f'theorem {bounds} : ∀ i : Fin {n}, {stride}*{val}+({d}+1)≤{short} := by decide +kernel',
          f'theorem {numbers}_checked :'+local+' := by decide +kernel']
    measure='box_prefix_block' if kind=='Signed' else 'box_prefix_sum'
    semantic=[f'private theorem congruence : {tag}Output {k} ≡ {word} [ZMOD {shortm}] :=',
       f'  box_prefix_f1_mod {largem} {shortm} (by decide +kernel) {arrs} {k} {flag}',
       f'theorem {out}_checked :'+goal+' := by','  intro i',
       f'  have eqn := {measure} {w} {slots} {short} {val} {stride} {d} _ _ ({bounds} i) congruence',
       '  dsimp only','  rw [eqn]',f'  exact {numbers}_checked i']
    high_output=(tile=='BoxMargins149To198High' and (kind=='Signed' or (kind=='MajorJet' and k!=173))
                 and out.startswith('BoxTileShared149To198'+kind+'Replay'))
    if high_output:
        manifest=json.loads((SRC/'.olean_box'/(tile+'_points.json')).read_text())
        high_output=(k==174 or any(row[0]==k for row in manifest['entries']))
    plan_file=find_source_record(SRC,'bounded-prefix-rows',out+'.json')
    route=json.loads(plan_file.read_text()) if plan_file else None
    if route is not None or high_output or has_source_record(SRC,'direct-prefix-replays',out+'.lean'):
        q_limit=route['q_limit'] if route else None
        physical=tag+'Second'+str(k)+(('Prefix'+str(q_limit)) if q_limit is not None else '')
        if not (SRC/(physical+'.lean')).exists():
            from second_fragments import emit as emit_second
            emit_second(tile,kind,k,span=route['span'] if route else 16,q_limit=q_limit)
        originals=(module_text([*imports,'BoxPrefixData'],code),module_text(['BoxPrefixProduct',numbers],semantic))
        reuse_full_word(tile,kind,k,out,originals,q_limit=q_limit)
    else:
        write_module(numbers,[*imports,'BoxPrefixData'],code)
        write_module(out,['BoxPrefixProduct',numbers],semantic)
    return out

def reuse_full_word(tile,kind,k,name,originals=None,q_limit=None):
    """Read a second set of q columns from a bounded convolution already used on this beta row."""
    import re
    from emit_tile_stages import write_text_if_changed
    main=tile.replace('BoxMargins','BoxTile')+kind+'Second'+str(k)
    if q_limit is not None:main+='Prefix'+str(q_limit)
    number=SRC/(name+'Numbers.lean');link=SRC/(name+'.lean')
    if originals is None:originals=(number.read_text(),link.read_text())
    numerical,semantic=originals
    if ('import '+main+'\n') in semantic:return
    full=(SRC/(main+'.lean')).read_text()
    modulus=re.search(r'^private def m : Int := (.+)$',full,re.M)[1]
    lhs=main+'GSquareAt'+str(k+1);rhs=main+'PSquareAt'+str(k+1)
    expected=lhs+'Value%m'+('-' if kind=='Signed' else '+')+rhs+'Value%m'
    if f'def {main}Value : Int := {expected}\n' not in full:raise ValueError(main)
    val=expected.replace('%m','%('+modulus+':Int)')
    numerical,n=re.subn(r'^def '+name+r'Word : Int := boxPrefixF1 .+$',
        f'def {name}Word : Int := {val}',numerical,flags=re.M)
    if n!=1 or 'import BoxPrefixData\n' not in numerical:raise ValueError(number)
    numerical=numerical.replace('import BoxPrefixData\n',f'import {lhs}\nimport {rhs}\n')
    short=re.search(r'^private theorem congruence : .+ \[ZMOD (.+)\] :=$',semantic,re.M)[1]
    proof=(f'  congrArg (fun z : Int => z % {short}) {main}_value'
           if q_limit is None else f'  {main}_congr')
    semantic,n=re.subn(r'^  box_prefix_f1_mod .+$',proof,semantic,flags=re.M)
    if n!=1:raise ValueError(link)
    archive=SRC/'.olean_box'/'direct-prefix-replays';archive.mkdir(exist_ok=True)
    for source,text in zip((number,link),originals):
        saved=archive/source.name
        if not has_source_record(SRC,'direct-prefix-replays',source.name):write_text_if_changed(saved,text)
    write_text_if_changed(number,numerical)
    write_text_if_changed(link,'import '+main+'\n'+semantic)


def final_prefix(tile,kind,k):
    """Use just the required q columns of a physical output row."""
    from emit_tile_stages import write_text_if_changed
    name=tile.replace('BoxMargins','BoxTile')+kind+'Replay'+str(k)
    if not (SRC/(name+'Numbers.lean')).is_file():
        raw=(SRC/(name+'.lean')).read_text()
        archive=SRC/'.olean_box'/'full-width-final-rows'
        archive.mkdir(exist_ok=True)
        saved=archive/(name+'.lean')
        original=find_source_record(SRC,'full-width-final-rows',saved.name)
        if original and raw!=original.read_text():raise ValueError(name)
        if not original:write_text_if_changed(saved,raw)
        emit(tile,kind,k,source=name,output=name,source_text=raw)
    return name


def bounded_row(tile,group,kind,k,span):
    from second_fragments import emit as emit_second
    from emit_tile_stages import write_text_if_changed
    manifest=json.loads((SRC/'.olean_box'/(group+'_points.json')).read_text())
    limit=max(row[1] for row in manifest['entries'] if row[0]==k)
    name=group.replace('BoxMargins','BoxTile')+kind+'Replay'+str(k)
    if group==tile:final_prefix(tile,kind,k)
    emit_second(tile,kind,k,span=span,q_limit=limit)
    originals=None
    link=find_source_record(SRC,'direct-prefix-replays',name+'.lean')
    if link:
        numbers=find_source_record(SRC,'direct-prefix-replays',name+'Numbers.lean')
        if not numbers:raise FileNotFoundError(name+'Numbers.lean')
        originals=(numbers.read_text(),link.read_text())
    folder=SRC/'.olean_box'/'bounded-prefix-rows';folder.mkdir(exist_ok=True)
    write_text_if_changed(folder/(name+'.json'),json.dumps(dict(q_limit=limit,span=span)))
    reuse_full_word(tile,kind,k,name,originals,q_limit=limit)
    return name


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('kind');p.add_argument('k',type=int)
    a=p.parse_args();print(emit(a.tile,a.kind,a.k))

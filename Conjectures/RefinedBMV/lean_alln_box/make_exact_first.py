"""Witnesses for a complete-polynomial F1 computation at the first box point."""
from pathlib import Path
from exact_row import exact_row


def write_modules(width,stride,rows,masses,cs):
    src=Path(__file__).resolve().parent
    kmax,lmax,d=18,13,18
    base=1<<width
    # Conservative uniform row bound for the triple product.
    bound=(kmax+1)**2*(masses["G"]**2*masses["H"]+masses["P"]**2*masses["Q"])
    assert 2*bound < base
    for name,rr in rows.items():
        mod=f"BoxExactFirst{name}"
        lines=["import BoxSeedRows","import BoxRowLiteral",f"import BoxInput{'PData' if name=='P' else name}","",
               "namespace RefinedBMV.AllNCubic.Interior","","set_option maxRecDepth 40000","set_option maxHeartbeats 0","",
               f"def {mod}Config : BoxSeedLayout := ⟨{kmax},{lmax},{d},0,{width},{stride},1,1⟩", ""]
        if name=="P":
            lines.insert(0,"import BoxFirstAxisPData")
            lines += [
                "private def cachedPack (k : Fin 19) := boxCachedPack boxInputP BoxExactFirstPConfig.sourceBase",
                "  (fun a => (BoxFirstAxisPBetaV a)[k.val]?.getD 0) (fun a => (BoxFirstAxisPQV a)[0]?.getD 0)",
                "private def cachedMass (k : Fin 19) := boxCachedMass boxInputP",
                "  (fun a => (BoxFirstAxisPBetaM a)[k.val]?.getD 0) (fun a => (BoxFirstAxisPQM a)[0]?.getD 0)",
                "private theorem cachedPack_eq (k : Fin 19) :",
                "    BoxExactFirstPConfig.groupPacked boxInputP k.val = cachedPack k := by",
                "  rw [box_grouped_raw_eval]; symm",
                "  exact box_cache_packed boxInputP _ _ _ _ _ _ _ _",
                "    (fun a ha => (BoxFirstAxisPBetaLookup k _ (BoxFirstAxisPBetaLabelsCover a ha)).1)",
                "    (fun a ha => (BoxFirstAxisPQLookup _ (BoxFirstAxisPQLabelsCover a ha)).1)",
                "private theorem cachedMass_eq (k : Fin 19) :",
                "    BoxExactFirstPConfig.groupMass boxInputP k.val = cachedMass k := by",
                "  rw [box_grouped_raw_mass]; symm",
                "  exact box_cache_mass boxInputP _ _ _ _ _ _",
                "    (fun a ha => (BoxFirstAxisPBetaLookup k _ (BoxFirstAxisPBetaLabelsCover a ha)).2)",
                "    (fun a ha => (BoxFirstAxisPQLookup _ (BoxFirstAxisPQLabelsCover a ha)).2)", ""]
        digits=[]
        for k,r in enumerate(rr):
            z=int(r)
            cells=[]
            for i in range((lmax+1)*stride):
                c=((z+base//2)&(base-1))-base//2
                z=(z-c)>>width
                if c: cells.append(f"{i}:{c}")
            assert z==0
            digits.append(f"{mod}Row{k}")
            lines += [f'def {digits[-1]} : Int := boxRowLiteral {width} "{",".join(cells)}"']
        # Separate checks bound kernel memory and make each failed row identifiable.
        lines += [f'def {mod}Rows : Array Int := #[{", ".join(digits)}]',""]
        for k in range(kmax+1):
            lines += [f'theorem {mod}Check{k} : {mod}Config.groupPacked boxInput{name} {k} = {digits[k]} ∧',
                      f'    {mod}Config.groupMass boxInput{name} {k} ≤ (0x{masses[name]:x}:Int) := by',
                      *([f'  rw [cachedPack_eq (⟨{k}, by decide +kernel⟩ : Fin 19),cachedMass_eq (⟨{k}, by decide +kernel⟩ : Fin 19)]'] if name=='P' else []),
                      '  decide +kernel',""]
        lines += ["end RefinedBMV.AllNCubic.Interior",""]
        target=src/(mod+".lean")
        value="\n".join(lines)
        if not target.exists() or target.read_text()!=value: target.write_text(value)
    name="BoxExactFirstClaim"
    norm = [int(c)*22**(stride-1-i) for i,c in enumerate(cs)]
    raw = ", ".join(hex(int(c)) for c in cs)
    scaled = ", ".join(hex(c) for c in norm)
    lines=[*(f"import BoxExactFirst{f}" for f in ("G","H","P","Q")),"import BoxJetCheck","",
           "namespace RefinedBMV.AllNCubic.Interior","", "set_option maxRecDepth 20000","set_option maxHeartbeats 0","",
           f"def boxFirstRaw : Array Int := #[{raw}]",
           f"def boxFirstControls : BoxIntegerJet := ⟨#[{scaled}],0⟩",
           f"def boxFirstModulus : Int := (1 <<< {width*stride*(lmax+1)} : Nat)",
           "def boxFirstWord : Int := boxRowTriple boxFirstModulus BoxExactFirstGRows BoxExactFirstHRows 18 -",
           "  boxRowTriple boxFirstModulus BoxExactFirstPRows BoxExactFirstQRows 18",
           "theorem box_first_read : ∀ j : Fin "+str(stride)+",",
           f"    boxLane {width} {stride*(lmax+1)} ({stride*lmax}+j.val) boxFirstWord = boxFirstRaw[j.val]?.getD 0 ∧",
           f"    boxFirstControls.atDegree j.val = (boxFirstRaw[j.val]?.getD 0)*22^({stride-1}-j.val) := by",
           "  decide +kernel",f"theorem box_first_controls : boxFirstControls.signCheck {stride-1} = true := by",
           "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    (src/(name+".lean")).write_text("\n".join(lines))


if __name__=="__main__":
    exact_row(18,13,emit=write_modules)

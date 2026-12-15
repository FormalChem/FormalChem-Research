"""Assemble factor rows and checked square rows into the mathematical F1 tile interface."""
import argparse
import json
from emit_tile_stages import SRC,write_module


def factor(tile,n,info,row_modules=None):
    k=info["betaCap"]
    w=info["widths"]
    t=tile.replace("BoxMargins","BoxTile")
    base=t+"Source"+n
    cfg=base+"Config";charge=base+"Charge"
    root=t+"Factor"+n
    inputs=[base+"Row"+str(i) for i in range(k+1)]
    body=["set_option maxRecDepth 50000","set_option maxHeartbeats 0",""]
    totals=[("Norm","sumNorm"),("UpperNorm","sumUpper"),("KeptMass","sumKept"),("Mass","sumMass")]
    for suf,field in totals:
        body += [f"def {root}{suf} : Array Int := #["+ ", ".join(name+suf for name in inputs)+"]"]
    body += [f"def {root} : BoxFactorData boxInput{n} {cfg} {charge} {w['MajorJet']} {w['LowerNorm']} {w['UpperNorm']} {w['Mass']} where",
             ]
    for field,z in [('signed','Signed'),('kept','MajorJet'),('norms','LowerNorm'),('upper','UpperNorm'),('masses','Mass')]:
        body += [f"  {field} := {t}{z}{n}Rows"]
    for suf,field in totals:body += [f"  {field} := {root}{suf}"]
    body += ["  width := by decide +kernel","  stride := by decide +kernel","  noOverlap := by decide +kernel",
             "  rates := by decide +kernel","  raised := by",
             (f"    intro k l; unfold {charge}; split <;> decide +kernel" if n=="Q" else "    intro k l; change (0 : ℤ) ≤ 1; decide +kernel"),
             "  checked k hk := by",f"    change k≤{k} at hk","    interval_cases k"]
    for r in inputs:body += [f"    · exact ⟨{r}_signed,{r}_norms,{r}_major,{r}_mass⟩"]
    if n!="Q":
        write_module(root,["BoxFactorData",*(inputs if row_modules is None else row_modules)],body)
        return
    # Positive beta rows of gapL(q)^4 vanish, including every rounding charge.
    primitive=t+"QSupport"
    pnames=[t+z+"QRows" for z in ("Signed","LowerNorm","UpperNorm","MajorJet","Mass")]
    totals0=[root+z for z,_ in totals]
    minimal=[f"def {root}{suf} : Array Int := #[{inputs[0]}{suf}]" for suf,_ in totals]
    zgoal=" ∧ ".join(f"{r}[i.val+1]?.getD 0=0" for r in pnames+totals0)
    write_module(primitive,[inputs[0]],["set_option maxRecDepth 40000",*minimal,
        f"theorem {primitive}_zero (i : Fin {k}) : {zgoal} := by revert i; decide +kernel"])
    body=body[:3]+body[3+len(totals):body.index("  checked k hk := by")]
    body += ["  checked k hk := by","    cases k with","    | zero =>",
             f"      exact ⟨{inputs[0]}_signed,{inputs[0]}_norms,{inputs[0]}_major,{inputs[0]}_mass⟩",
             "    | succ k =>",
             f"      obtain ⟨zs,zn,zu,zk,zm,tn,tu,tk,tm⟩ := {primitive}_zero ⟨k,by change k+1≤{k} at hk; omega⟩",
             "      have hk0 : k+1≠0 := Nat.succ_ne_zero _",
             f"      have delta : ∀ l, {charge} (k+1) l=0 := by simp [{charge}]",
             "      simp only [Fin.val_mk] at zs zn zu zk zm tn tu tk tm",
             "      rw [zs,zn,zu,zk,zm,tn,tu,tk,tm]",
             f"      refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩",
             f"      · rw [box_q_zero_mass {cfg} _ hk0]; decide +kernel",
             "      · apply box_q_empty_signed _ _ hk0 <;> decide +kernel",
             "      · apply box_q_empty_norm _ _ _ hk0 _ (fun _ => rfl) <;> decide +kernel",
             "      · apply box_q_empty_norm _ _ _ hk0 _ delta <;> decide +kernel",
             "      · apply box_q_empty_norm _ _ _ hk0 _ (fun _ => rfl) <;> decide +kernel",
             "      · apply box_q_empty_norm _ _ _ hk0 _ delta <;> decide +kernel",
             "      · apply box_q_empty_major _ _ hk0 <;> decide +kernel",
             "      · apply box_q_empty_major _ _ hk0 <;> decide +kernel",
             f"      · exact box_q_empty_total {cfg} _ hk0 _",
             f"      · exact box_q_empty_total {cfg} _ hk0 _"]
    write_module(root,["BoxFactorData","BoxQEmpty",primitive],body)


def stage(tile,kind,info):
    t=tile.replace("BoxMargins","BoxTile");tag=t+kind;K,L,D,P=map(info.get,["betaCap","qCap","degree","precision"])
    w=info['widths'][kind];eps=kind in ('Signed','MajorJet')
    folds={"Signed":("signed","signedTable"),"MajorJet":("kept","keptTable"),"LowerNorm":("norm","lowerTable"),
           "UpperNorm":("upperNorm","upperTable"),"Mass":("mass","massTable")}
    prop,table=folds[kind]
    def plane(n):
        raw=f"(boxInputNumbers boxInput{n} {K} {L} {P} {D} {t}Source{n}Charge).{prop}"
        return "("+raw+")" if eps else f"(boxLiftScalar {raw})"
    body=["set_option maxRecDepth 50000","set_option maxHeartbeats 0","",
          f"def {tag}Stage : BoxF1Stage "+" ".join(plane(n) for n in "GHPQ")+f" {K} {L} {D if eps else 0} {3*D+1 if eps else 1} {w} where",
          *(f"  {n} := {t}Factor{n}.{table}" for n in "GHPQ"),
          f"  gs := {tag}GSquareRows",f"  ps := {tag}PSquareRows","  positive_width := by decide +kernel",
          "  carries := by decide +kernel","  safe := by decide +kernel"]
    square_checks=[]
    for n,field in [('G','g_square'),('P','p_square')]:
        square_checks += [tag+n+"SquareCheck"+str(i) for i in range(K//8+1)]
        body += [f"  {field} i hi := by","    interval_cases i"]
        for i in range(K+1):body += [f"    · exact box_square_checkpoint _ _ _ {tag}{n}SquareCheck{i//8}_{i}"]
    body += ["",f"theorem {tag}Stage_word (k : Nat) : {tag}Stage.word k "+('true' if kind=='Signed' else 'false')+
             f" = {tag}Output k := rfl"]
    write_module(tag+"Stage",["BoxStageSound",tag+"Output",*(t+"Factor"+n for n in "GHPQ"),*square_checks],body)


def merged(tile,info):
    t=tile.replace("BoxMargins","BoxTile");K,L,D,P=map(info.get,["betaCap","qCap","degree","precision"])
    kinds=[('ws','signed','Signed'),('wk','kept','MajorJet'),('wn','lower','LowerNorm'),
           ('wu','upper','UpperNorm'),('wm','total','Mass')]
    body=[f"def {t} : BoxPhaseTile {K} {L} {P} {D} where",
          *(f"  {wf} := {info['widths'][kind]}" for wf,field,kind in kinds),
          *(f"  {field} := {t}{kind}Stage" for wf,field,kind in kinds)]
    write_module(t,["BoxTileCertificate",*(t+kind+"Stage" for _,_,kind in kinds)],body)

    proof=[f"theorem {t}_arithmetic : {t}.arithmetic = {t}Arithmetic := rfl","",
           f"theorem {t}_nonneg {{count : ℕ}} (term : Fin count → Term)",
           "    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →",
           "      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)",
           f"    (k l : ℕ) (h : l ∈ {t}Cols k) (e : ℝ) (he : InRange 22 e) :",
           "    0 ≤ coeff Finset.univ term 20 4 k l e := by",
           f"  apply box_point_nonneg term hrep {t} (by decide +kernel) (by decide +kernel) k l _ e he",
           f"  rw [{t}_arithmetic]",f"  exact {t}_points k l h"]
    write_module(t+"Proof",["BoxArithmeticSound",t,t+"Points"],["open Finset","noncomputable section","",*proof,"","end"])


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('--factor',choices=list('GHPQ'))
    p.add_argument('--stage',choices=['Signed','MajorJet','LowerNorm','UpperNorm','Mass']);p.add_argument('--merged',action='store_true')
    a=p.parse_args()
    if not a.tile.isidentifier():p.error('invalid tile prefix')
    info=json.loads((SRC/'.olean_box'/(a.tile+'_planes')/'layout.json').read_text())
    if a.factor:factor(a.tile,a.factor,info)
    if a.stage:stage(a.tile,a.stage,info)
    if a.merged:merged(a.tile,info)

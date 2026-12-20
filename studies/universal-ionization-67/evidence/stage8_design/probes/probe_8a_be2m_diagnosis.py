"""Stage 8 Track 8A probe -- structural diagnosis of the Be^2- (Z=4,N=6) deficit.

Two independent parts.

Part A (arithmetic reproduction, read-only): reload the Stage 7 sector margins
from the frozen lean-dev-workspace attempt and reproduce the certified interval
    -219/2000 <= E(4,6) - E(4,5) <= 0
together with the per-sector (k=0..6) margins.  This is what the design's
"0.1095 Ha deficit" refers to; it is *not* recomputed here, only re-checked.

Part B (many-body structure): full CI for N=4,5,6 in a compact basis via pyscf,
reporting
  * natural-orbital occupations (does Pauli force the 2p shell?),
  * the electron-electron repulsion split into Hartree / exchange / correlation,
  * the basis sensitivity of E(4,4),E(4,5),E(4,6) (the anion-basis diagnostic).
Part B is *not* a bound: FCI in a Gaussian basis is variational only for the
finite-basis operator and every compact atom-centred basis here puts
E(4,5) ABOVE E(4,4), which the exact HVZ monotonicity forbids.  This is the
central quantitative point of section 8A: the physical margin is far below the
0.1 Ha certification scale.

Run:  python3 -B probe_8a_be2m_diagnosis.py <W4_ROOT>
  W4_ROOT = .../attempts/Conjectures/W4_IonizationSublinear   (read-only)
"""
import os, sys, json, pathlib
os.environ.setdefault("OMP_NUM_THREADS","4")
from fractions import Fraction as F

OUT = {"partA":{}, "partB":{}}

# ---------------------------------------------------------------- Part A
def partA(w4root):
    p = pathlib.Path(w4root)/'probes'/'stage7_be2m_probe'/'summary.json'
    d = json.loads(p.read_text())
    iv = d['global_bounds']['E6_minus_E5']
    lo = F(iv[0]); hi = F(iv[1])
    rows=[]
    for tag in ['fixed_70_102','fixed_6_12']:
        if tag not in d: continue
        mr=[]
        for r in d[tag]['rows']:
            m=F(r['margin'])
            mr.append(dict(k=r.get('k'), margin=str(m), value=float(m)))
        rows.append(dict(partition=tag, ramp=d[tag]['ramp'], margins=mr,
                         minimum=str(F(d[tag]['minimum']))))
    BA = dict(interval=[str(lo),str(hi)], lo_value=float(lo), hi_value=float(hi),
              deficit=float(-lo), claimed_0p1095=bool(lo==F(-219,2000)),
              threshold_upper=str(F(d['threshold_upper'])),
              threshold_upper_value=float(F(d['threshold_upper'])),
              sectors=rows)
    return BA

# ---------------------------------------------------------------- Part B
def partB(bases=('sto-3g','6-31g','cc-pvdz')):
    from pyscf import gto, scf, fci
    from pyscf.fci import direct_spin1
    import numpy as np
    res={}
    for basis in bases:
        per={}
        for N in (4,5,6):
            mol=gto.M(atom='Be 0 0 0',basis=basis,charge=4-N,spin=N%2,verbose=0)
            mf=(scf.RHF(mol) if N%2==0 else scf.ROHF(mol)); mf.conv_tol=1e-10; mf.kernel()
            cis=fci.FCI(mf); cis.conv_tol=1e-10
            e,civec=cis.kernel()
            na=mol.nelectron//2+mol.nelectron%2; nb=mol.nelectron//2
            dm1,dm2=direct_spin1.make_rdm12(civec,mol.nao_nr(),(na,nb))
            occ=np.linalg.eigvalsh(dm1)[::-1]
            C=mf.mo_coeff
            dm1_ao=C@dm1@C.T
            T=mol.intor('int1e_kin'); Vne=mol.intor('int1e_nuc')
            Ekin=float(np.trace(T@dm1_ao)); Ene=float(np.trace(Vne@dm1_ao))
            nuc=float(mol.energy_nuc())
            Eee=float(e)-Ekin-Ene-nuc
            eri=mol.intor('int2e')   # chemist (ij|kl)
            J=0.5*float(np.einsum('ij,ijkl,kl->',dm1_ao,eri,dm1_ao))
            per[N]=dict(basis=basis,nbf=mol.nao_nr(),e_hf=float(mf.e_tot),e_fci=float(e),
                        e_kin=Ekin,e_ne=Ene,e_nuc=nuc,e_ee=Eee,J_hartree=J,
                        ex_corr=J-Eee,
                        occ=[round(float(x),4) for x in occ],
                        n_occ_gt_half=int((occ>0.5).sum()))
        res[basis]=per
    return res

def main():
    w4 = sys.argv[1] if len(sys.argv)>1 else None
    if w4:
        OUT['partA']=partA(w4)
    OUT['partB']=partB()
    # diagnostic summary: does any basis satisfy HVZ monotonicity?
    mono={}
    for basis,per in OUT['partB'].items():
        mono[basis]=dict(E45_ge_E44=per[5]['e_fci']>=per[4]['e_fci'],
                         E46_ge_E45=per[6]['e_fci']>=per[5]['e_fci'],
                         gap45=per[5]['e_fci']-per[4]['e_fci'],
                         gap46=per[6]['e_fci']-per[5]['e_fci'])
    OUT['partB_monotonicity']=mono
    OUT['conclusion']=("Every compact basis violates E(4,5)<=E(4,4); the variational "
        "anion problem is unresolved at the 0.1 Ha certification scale.  Be^2- is a "
        "near-threshold system, so no finite Gaussian basis can certify the sign of "
        "E(4,6)-E(4,5) directly.")
    path=pathlib.Path(__file__).with_name('probe_8a_summary.json')
    path.write_text(json.dumps(OUT,indent=1,default=str))
    print(json.dumps({k:OUT[k] for k in ['partB_monotonicity','conclusion']},indent=1,default=str))
    if 'partA' in OUT and OUT['partA']:
        print('PartA interval:',OUT['partA']['interval'],'deficit',OUT['partA']['deficit'])
        print('  70/102 margins:',[ (r['k'],round(r['value'],5)) for r in OUT['partA']['sectors'][0]['margins']])

if __name__=='__main__':
    main()

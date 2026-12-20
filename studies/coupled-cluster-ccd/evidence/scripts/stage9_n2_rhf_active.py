"""Regenerate the N2 RHF and active-space witnesses. Only Lean verifies the bounds."""
import itertools as it
import json
from pathlib import Path

import stage9_n2_first_principles as base
from stage9_n2_first_principles import D, Model, digits, fixed, Q, IRREP, SAO_DEF
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
HEADER = """
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

"""
END = """
end
end W4_CoupledCluster.CCN2RHFBranch
"""


def emit(name, deps, body):
    imports = ''.join(f'import Conjectures.CoupledCluster.{d}\n' for d in deps)
    (ROOT / (name + '.lean')).write_text(imports + HEADER + body + END)


def vec(items):
    return '![' + ',\n  '.join(items) + ']'


def source(s):
    eng = base.SubEngine(s)
    overlap, h, eri = {}, {}, {}
    for i, j in it.combinations_with_replacement(range(10), 2):
        if IRREP[i] == IRREP[j]:
            overlap[i,j], h[i,j] = eng.sao_1e(i,j)
    X = base.cholesky_sao(overlap)[1]
    for (a,b),(c,d) in base.build_ao_reps()[0]:
        eri[(a,b),(c,d)] = eng.two_ao(a,b,c,d)
    return h, X, eri


def fine(p):
    q = p.fit(16)
    # Cover differences in rounding order in the primitive recurrences.
    return q._replace(error=q.error * 11 // 10 + 200000)


def row(p):
    v = list(digits(p.c))
    return f'⟨{v}, {p.error}⟩'


def inputs(data):
    code = '''structure Witness where
  coeff : List ℤ
  error : ℤ

def Witness.model (w : Witness) : TM := { TM.row w.coeff with e := w.error }

def Witness.check (w : Witness) (p : TM) : Bool :=
  N2TM.forceTM (p.sub (TM.row w.coeff)) fun r =>
    N2TM.forceTM r.tighten fun t => t.ok && decide (t.m + r.e ≤ w.error)

theorem Witness.sound {w : Witness} {p : TM} {x y : ℝ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hc : w.check p = true) : w.model.Mem x y := by
  simp only [check, N2TM.forceTM_eq, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  have h := TM.rad_bound hx (TM.mem_sub hp (TM.mem_row x w.coeff)) hc.1
  rw [sub_mul, div_mul_cancel₀ _ (by norm_num [D])] at h
  exact fun _ => ⟨_, TM.rep_row _ _, h.trans (Int.cast_le.mpr hc.2)⟩

'''
    for i, name in enumerate(('coreW','invW')):
        def matrix(m):
            return vec(vec(row(fine(m[a,b])) if (a,b) in m else '⟨[],0⟩'
                           for b in range(10)) for a in range(10))
        code += f'def {name} : SubInt → AO → AO → Witness := ' + vec(matrix(d[i]) for d in data) + '\n\n'
    code += 'def eriW : SubInt → Fin 199 → Witness := ' + vec(
        vec(row(fine(p)) for p in d[2].values()) for d in data)
    code += '''

def aoCheck (s : SubInt) (k : Fin 199) : Bool :=
  let ((a,b),(c,d)) := aoRep k
  (eriW s k).check (FastTM.toTM (FastERI.fastTwo s a b c d))

def batch (ks : List (Fin 199)) := ks.all fun k => aoCheck 0 k && aoCheck 1 k

theorem batch_ok {ks : List (Fin 199)} (h : batch ks = true) (s : SubInt)
    {k : Fin 199} (hk : k ∈ ks) : aoCheck s k = true := by
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h k hk)
  fin_cases s
  · exact hb.1
  · exact hb.2
'''
    emit('CCN2RHFBranchInputs',['CCN2ERIData'],code)
    groups = [[base.build_ao_reps()[1][i:i+8] for i in range(0,24,8)]] + base.TWO_CENTER_BATCHES
    groups = [g[:(len(g)+1)//2] for g in groups] + [g[(len(g)+1)//2:] for g in groups]
    for idx, batches in enumerate(groups):
        ns = [f'indices{idx}_{i}' for i in range(len(batches))]
        code = ''
        for n,b in zip(ns,batches):
            code += f'def {n} : List (Fin 199) := {b}\n'
            code += f'private theorem {n}_ok : batch {n} = true := by decide +kernel\n'
        code += f'def group{idx} := ' + ' ++ '.join(ns) + '\n'
        code += f'''theorem group{idx}_ok (s : SubInt) {{k : Fin 199}} (h : k ∈ group{idx}) :
    aoCheck s k = true := by
  refine batch_ok (ks := group{idx}) ?_ s h
'''
        if len(ns) > 1:
            code += f'  simp only [group{idx}, batch, List.all_append, Bool.and_eq_true_iff]\n'
            expr = ns[0]+'_ok'
            for n in ns[1:]:
                expr = '⟨' + expr + ', ' + n + '_ok⟩'
            code += f'  exact {expr}\n'
        else:
            code += f'  exact {ns[0]}_ok\n'
        emit('CCN2RHFBranchAO'+str(idx),['CCN2RHFBranchInputs'],code)


def total(terms):
    return sum(terms, Model.from_row([]))


def matrix_data(data):
    h, X, ao = data
    X = {k:fine(v) for k,v in X.items()}
    ao = {k:fine(v) for k,v in ao.items()}
    def cols(i):
        return [(k,X[k,i]) for k in range(i+1) if (k,i) in X]

    from functools import cache
    @cache
    def sao(i,j,k,l):
        g = Model.from_row([])
        for ijkl in it.product(*[[(a,1),(b,s)] for a,b,s in map(SAO_DEF.__getitem__,(i,j,k,l))]):
            abc, sign = base.canon_ao(*(x[0] for x in ijkl))
            if abc is not None:
                g += ao[abc] if sign * np.prod([x[1] for x in ijkl]) > 0 else -ao[abc]
        return g.tighten()

    @cache
    def eri(i,j,k,l):
        def go(ix, prev):
            if not ix:
                return sao(*prev)
            return total(x*go(ix[1:],prev+(a,)) for a,x in cols(ix[0])).tighten()
        return go((i,j,k,l),()).tighten()

    @cache
    def hx(i,j):
        return total(x*total(y*fine(h[min(a,b),max(a,b)]) for b,y in cols(j)).tighten()
                     for a,x in cols(i)).tighten()

    @cache
    def K(i,j,k,l):
        t = eri(i,j,k,l)
        return (t+t-eri(i,k,l,j)).tighten()

    @cache
    def full(i,j,pi=True):
        return (hx(i,j)+total(K(i,j,k,k) for k in ([0,1,2,6,7] if pi else []))).tighten()

    return full, K, eri, X


def coeff(p,n):
    v = list(digits(p.c))
    return (v+[0]*n)[:n]


def scalar(p):
    return coeff(p,1)[0]/D


def center(p,n=16):
    return Model.from_row(coeff(p,n))


def unit(v, inv=None):
    a,b = v
    one = Model.from_row([D])
    y = (one+a*a+b*b).tighten()
    if inv is None:
        inv = center(base.inv_tm(center(y),16)[0])
    z = inv._replace(error=(one-y*inv).radius())
    return [(a+a)*z,(b+b)*z,(one-(z+z)).tighten()], inv


def rho(v,k,l):
    return (Model.from_row([D if k==l else 0])-v[k]*v[l]).tighten()


def field(data,b,u):
    full,K = data[:2]
    return [[(full(i,j)+total(rho(u,k,l)*K(i,j,3+k,3+l) for k,l in it.product(range(3),repeat=2))).tighten()
             for j in range(3*b,3*b+3)] for i in range(3*b,3*b+3)]


def residual(data,b,t,u=None,hint=None):
    v, inv = unit(t,hint)
    f = field(data,b,v if b else u)
    fv = [total(x*y for x,y in zip(r,v)).tighten() for r in f]
    # The first two Cayley columns are e_i - v_i (a,b,-1).
    d = (-fv[2]+total(t[i]*fv[i] for i in range(2))).tighten()
    return [fv[i]-v[i]*d for i in range(2)], inv


def solve(data,b,u=None):
    t = [fixed(Q(6,1000)),fixed(Q(-1,10))] if b else [fixed(Q(-3,1000)),fixed(Q(2,10))]
    def fun(x):
        return np.array(list(map(scalar,residual(data,b,[fixed(Q(str(a))) for a in x],u)[0])))
    from scipy.optimize import root
    x = root(fun,list(map(scalar,t)),tol=1e-12).x
    J = np.array([(fun(x+e)-fun(x-e))/2e-6 for e in np.eye(2)*1e-6]).T
    pre = [[fixed(Q(round(z*10**12),10**12)) for z in r] for r in np.linalg.inv(J)]
    for _ in range(18):
        f,hint = residual(data,b,t,u)
        t = [center(t[i]-total(a*c for a,c in zip(r,f))) for i,r in enumerate(pre)]
    f,hint = residual(data,b,t,u)
    corr = [total(a*c for a,c in zip(r,f)) for r in pre]
    print('block',b,'reference',list(map(scalar,t)),'J',J,'err',[x.radius()/D for x in corr],
          'tail',[sum(map(abs,coeff(z,16)[8:]))/D for z in t])
    return t,hint,pre


def make_curves(data):
    curves = []
    for m in data:
        d = matrix_data(m)
        u = solve(d,1)
        w = solve(d,0,unit(u[0],u[1])[0])
        curves.append((w,u))
    code = 'def curve : SubInt → Pair → Pair → List ℤ := ' + vec(
        vec(vec(str(coeff(a,16)) for a in t) for t,_,_ in pair) for pair in curves)
    code += '\n\ndef hint : SubInt → Pair → List ℤ := ' + vec(
        vec(str(coeff(i,16)) for _,i,_ in pair) for pair in curves)
    code += '\n\ndef preZ : SubInt → Pair → Pair → Pair → ℤ := ' + vec(
        vec(vec(vec(str(coeff(a,1)[0]) if scalar(a) >= 0 else '('+str(coeff(a,1)[0])+')'
                    for a in r) for r in P) for _,_,P in pair) for pair in curves) + '\n'
    emit('CCN2RHFBranchData',['CCN2RHFBranchTransform'],code)
    return curves


def branch_checks():
    for s,b in it.product(range(2),repeat=2):
        name = f'CCN2RHFBranchBounds{s}{b}'
        body = f'''theorem checked{s}{b} :
    ∀ i : Pair, verify {s} {b} i none = true ∧
      ∀ j : Pair, verify {s} {b} i (some j) = true := by
  decide +kernel
'''
        if b == 1:
            # Separate kernel calls release the temporary expressions of each column.
            prefix = ''.join(
                f'private theorem {tag} : ∀ i : Pair, verify {s} 1 i {arg} = true := by decide +kernel\n'
                for tag,arg in [('atCenter','none'), ('firstAxis','(some 0)'), ('secondAxis','(some 1)')])
            body = prefix + '\n' + body.replace('  decide +kernel', """  intro i
  refine ⟨atCenter i, ?_⟩
  intro j
  fin_cases j
  · exact firstAxis i
  · exact secondAxis i""")
        emit(name,['CCN2RHFBranchChecks'],body)


def quartets():
    pairs = list(it.combinations_with_replacement(range(10),2))
    return [(i,j,k,l) for (i,j),(k,l) in it.combinations_with_replacement(pairs,2)
            if IRREP[i]^IRREP[j] == IRREP[k]^IRREP[l]]


def fit_orth(p):
    q = p.fit(18)
    return q._replace(error=q.error + 1000000)


def orth_bank(data):
    keys = quartets()
    def index(i,j,k,l):
        return i*1000+j*100+k*10+l
    lut = sum(n << (9*index(*t)) for n,t in enumerate(keys))
    code = 'def orthKeys : Fin 292 → Sym.Quartet := ' + vec(
        str(((i,j),(k,l))) for i,j,k,l in keys) + '\n'
    code += f'def orthLut : ℕ := {hex(lut)}\n'
    code += 'def orthRows : SubInt → Fin 292 → Witness := ' + vec(
        vec(row(fit_orth(matrix[2](*k))) for k in keys)
        for matrix in map(matrix_data,data)) + '\n'
    emit('CCN2RHFBranchBank',['CCN2RHFBranchInputs'],code)


def orth_checks():
    import math
    batches, group, weight = [], [], 0
    for n,key in enumerate(quartets()):
        w = math.prod(i%3+1 if i<6 else 1 for i in key)
        if weight + w > 110:
            batches.append(group)
            group,weight = [],0
        weight += w
        group.append(n)
    batches.append(group)
    per_shard = 3
    deps = []
    shards = [batches[k:k+per_shard] for k in range(0,len(batches),per_shard)]
    # The last p-shell contractions are more expensive than the raw summand count suggests.
    shards.append([shards[7].pop(),shards[9].pop()])
    for idx, part in enumerate(shards):
        name = 'CCN2RHFBranchOrth'+str(idx)
        deps.append(name)
        code = ''
        ns = []
        for j,batch in enumerate(part):
            n = f'q{idx}_{j}'
            ns.append(n)
            code += f'def {n} : List (Fin 292) := {batch}\n'
            code += f'private theorem {n}_ok : ∀ s, {n}.all (orthCheck s) = true := by\n  intro s\n  fin_cases s <;> decide +kernel\n'
        code += f'def quartets{idx} := ' + ' ++ '.join(ns) + '\n'
        code += f'theorem quartets{idx}_ok (s : SubInt) : quartets{idx}.all (orthCheck s) = true := by\n'
        if len(ns)>1:
            code += f'  simp only [quartets{idx}, List.all_append, Bool.and_eq_true_iff]\n'
        expr = ns[0]+'_ok s'
        for n in ns[1:]:
            expr = '⟨' + expr + ', ' + n + '_ok s⟩'
        code += f'  exact {expr}\n'
        emit(name,['CCN2RHFBranchTransform'],code)
    code = 'set_option synthInstance.maxSize 4096 in\nprivate theorem covered : ∀ k : Fin 292,\n    ' + ' ∨ '.join(
        f'k ∈ quartets{i}' for i in range(len(deps))) + ' := by decide +kernel\n\n'
    code += 'theorem orthChecked (s : SubInt) (k : Fin 292) : orthCheck s k = true := by\n'
    code += '  rcases covered k with ' + ' | '.join('h' for _ in deps) + '\n'
    code += ''.join(f'  · exact List.all_eq_true.mp (quartets{i}_ok s) k h\n' for i in range(len(deps)))
    emit('CCN2RHFBranchOrth',deps,code)


def active(data, curves):
    from functools import cache
    d = matrix_data(data)
    @cache
    def g(i,j,k,l):
        (a,b),(c,e) = base.sort4(i,j,k,l)
        return fit_orth(d[2](a,b,c,e))
    v = []
    for (t,z,_),r in zip(curves,[200,30]):
        v.append(unit([x._replace(error=r*D//10**12+1) for x in t],z)[0])
    @cache
    def hf(i,j):
        def term(b,k,l):
            a,c = 3*b+k, 3*b+l
            x = g(i,j,a,c)
            return rho(v[b],k,l)*(x+x-g(i,a,c,j)).tighten()
        return (d[0](i,j,False)+total(term(*p) for p in it.product(range(2),range(3),range(3)))).tighten()

    def orbit(p, f):
        if p not in (2,5):
            return f([6,7,0,8,9,3][p])
        b = int(p==5)
        return total(v[b][k]*f(3*b+k) for k in range(3)).tighten()

    def gh(keys, fn, args=()):
        if not keys:
            return fn(*args)
        return orbit(keys[0],lambda a:gh(keys[1:],fn,args+(a,)))
    data7=json.loads((ROOT/'data/stage7_n2_active_mo.json').read_text())
    hm = [gh([i,i],hf) for i in range(6)]
    gm = [gh([i,j,k,l],g) for i,j,k,l,_ in data7['g_num']]
    return hm,gm


def compress(p):
    # Orthogonal projection modulo T8 for the public degree-seven model.
    # Round the omitted tail outwards before reducing the first sixteen terms.
    return base.compress(p.fit(16))


def make_active(data,curves):
    vals = [active(m,t) for m,t in zip(data,curves)]
    out = []
    code = 'open CCBeH2Integrals (PolyEnv)\nopen CCBeH2Integrals.Bank (unpack)\n'
    for s,(h,g) in enumerate(vals):
        out.append(dict(h=list(map(compress,h)),g=list(map(compress,g))))
        for name,rows in (('h',h),('g',g)):
            print(s,name,'error',max(p.error/D for p in rows),'degree7',
                  max(p['radius'] for p in out[-1][name]))
            if s==0:
                table=json.loads((ROOT/'data/stage7_n2_active_mo.json').read_text())
                ints=table['h_diagonal_num'] if name=='h' else [t[-1] for t in table['g_num']]
                print('point upper', max(float(abs(sum(Q(8,77)**i*c for i,c in enumerate(
                    digits(p.c)))/D-Q(z,10**12)) + Q(p.error,D)) for z,p in zip(ints,rows)))
    for name,n in [('h',6),('g',45)]:
        code += f'def {name}Env : SubInt → Fin {n} → PolyEnv := ' + vec(
            vec(base.render_env(row) for row in m[name]) for m in out) + '\n'
        code += f'def {name}Fine : Fin {n} → Witness := ' + vec(
            row(p.fit(16)._replace(error=p.fit(16).error+2000000)) for p in vals[0][name=='g']) + '\n'
    emit('CCN2ActiveMOEnvelopesData',['CCN2RHFBranchChecks'],code)
    return out


def active_checks():
    deps = []
    for s in range(2):
        name = f'CCN2ActiveMOEnvelopesH{s}'
        deps.append(name)
        emit(name,['CCN2ActiveMOEnvelopesModel'],f'''theorem hChecked{s} : ∀ p, checkH {s} p = true := by
  intro p
  fin_cases p <;> decide +kernel
''')
    for a in range(3):
        name = f'CCN2ActiveMOEnvelopesG{a}'
        deps.append(name)
        code = ''
        for n in range(3):
            i=15*a+5*n
            code += f'def keys{i} : List (Fin 45) := {list(range(i,i+5))}\n'
            code += f'theorem keys{i}_ok : ∀ s, keys{i}.all (checkG s) = true := by\n'
            code += '  intro s\n  fin_cases s <;> decide +kernel\n'
        emit(name,['CCN2ActiveMOEnvelopesModel'],code)
    code = '''theorem hChecked (s : SubInt) : ∀ p, checkH s p = true := by
  fin_cases s
  · exact hChecked0
  · exact hChecked1

private theorem coveredG : ∀ k : Fin 45,
    ''' + ' ∨ '.join(f'k ∈ keys{i}' for i in range(0,45,5)) + ''' := by decide +kernel

theorem gChecked (s : SubInt) (k : Fin 45) : checkG s k = true := by
  rcases coveredG k with h|h|h|h|h|h|h|h|h
'''
    code += ''.join(f'  · exact List.all_eq_true.mp (keys{i}_ok s) k h\n' for i in range(0,45,5))
    emit('CCN2ActiveMOEnvelopesChecks',deps,code)


def main():
    # The independent Stage 7 RHF run checks the AO convention and phase.
    # Its floating-point values do not enter the formal bounds.
    delta = base.run_stage7_rhf_check(*base.pyscf_n2(2.068))
    print('Stage 7 differences (integer h/g, unrounded h/g)', delta, flush=True)
    data = [source(s) for s in range(2)]
    inputs(data)
    orth_bank(data)
    orth_checks()
    curves = make_curves(data)
    branch_checks()
    envelopes = make_active(data,curves)
    active_checks()
    table7 = json.loads((ROOT/'data/stage7_n2_active_mo.json').read_text())
    meta = {
        'denominator': D,
        'chart': '(R-center)/half',
        'sao_order': base.SAO_NAMES,
        'active_order': ['2px+','2py+','3sigma_g','2py-','2px-','3sigma_u'],
        'active_characters': [6,7,0,2,3,5],
        'g_keys': [k[:4] for k in table7['g_num']],
        'degree7_error': {'h': '1/200000000', 'g': '1/1000000000'},
        'reference_error': '7/1000000000',
        'uniqueness_radius': '1/1000',
        'point_2068': {'h_error': '1/250000000', 'g_error': '1/1000000000'},
        'subintervals': []
    }
    for s in range(2):
        patch = dict(interval=base.SUB_CLOSED[s], center=float(base.SUBS[s][0]), half=0.154,
                     **envelopes[s])
        for name,(t,z,P),r in zip(('w','u'),curves[s],(200,30)):
            patch[name] = dict(reference=[coeff(a,8) for a in t], center=[coeff(a,16) for a in t],
                               center_error=f'{r}/1000000000000', reciprocal=coeff(z,16),
                               preconditioner=[[coeff(a,1)[0] for a in line] for line in P])
        meta['subintervals'].append(patch)
    (ROOT/'data/stage9_n2_rhf_active.json').write_text(json.dumps(meta,indent=2)+'\n')


if __name__ == '__main__':
    main()

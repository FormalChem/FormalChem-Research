module

public import FormalChemResearch.FancherHorowitz.OrbitFilter
public import FormalChemResearch.FancherHorowitz.Chamber113
public import FormalChemResearch.FancherHorowitz.Chamber135
public import FormalChemResearch.FancherHorowitz.Chamber171
public import FormalChemResearch.FancherHorowitz.Chamber181
public import FormalChemResearch.FancherHorowitz.Chamber231
public import FormalChemResearch.FancherHorowitz.Chamber254
public import FormalChemResearch.FancherHorowitz.Chamber281
public import FormalChemResearch.FancherHorowitz.Chamber291
public import FormalChemResearch.FancherHorowitz.Chamber293
public import FormalChemResearch.FancherHorowitz.Chamber294
public import FormalChemResearch.FancherHorowitz.Chamber300
public import FormalChemResearch.FancherHorowitz.Chamber305
public import FormalChemResearch.FancherHorowitz.Chamber52

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
open Relation Finset

def Covered (l : List Edge) :=
  ∀ p, Balanced (graph l) p → (∀ i j, graph l i j → 0 < p i j) →
    ∀ v d, Wins (graph l) p v d

private theorem via_points {es : List Edge} {c : Chart} {fs : List Witness} {B : List Pt}
    (hv : c.Valid es) (he : fs.all (fun f => f.check es c))
    (hs : ∀ {q}, Balanced (graph es) q → (∀ a b, graph es a b → 0 < q a b) →
      Solves c B q)
    (extend : ∀ {u d b}, (∑ a, u a = (0 : ℝ)) → Loss u d b (vertices c fs) → Loss u d b B) :
    Covered es := by
  intro q hq hp v D
  apply reduce_data c q v hv hq D
  intro d
  by_contra hn
  have hz : ∑ i, drift v q i = 0 := by
    simp only [drift, mul_sub, sum_sub_distrib, sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, hq.balance]
  exact hs hq hp v d (extend hz (lost_vertices d c q v fs he hn))

private theorem regular {es : List Edge} {c : Chart} {fs : List Witness}
    (hv : c.Valid es) (he : fs.all (fun f => f.check es c))
    (hs : ∀ {q}, Balanced (graph es) q → (∀ a b, graph es a b → 0 < q a b) →
      Solves c (vertices c fs) q) : Covered es :=
  via_points hv he hs (fun _ h => h)

theorem all_eligible : ∀ es ∈ eligible, Covered es := by
  simp only [eligible, List.forall_mem_cons]
  exact ⟨regular valid52 exposed52 solve52,
    regular valid55 exposed55 solve55,
    regular valid57 exposed57 solve57,
    regular valid61 exposed61 solve61,
    regular valid63 exposed63 solve63,
    regular valid65 exposed65 solve65,
    regular valid113 exposed113 solve113,
    regular valid116 exposed116 solve116,
    regular valid135 exposed135 solve135,
    regular valid141 exposed141 solve141,
    regular valid144 exposed144 solve144,
    regular valid150 exposed150 solve150,
    regular valid155 exposed155 solve155,
    regular valid156 exposed156 solve156,
    regular valid158 exposed158 solve158,
    regular valid160 exposed160 solve160,
    regular valid171 exposed171 solve171,
    regular valid172 exposed172 solve172,
    regular valid173 exposed173 solve173,
    regular valid174 exposed174 solve174,
    regular valid175 exposed175 solve175,
    regular valid176 exposed176 solve176,
    regular valid177 exposed177 solve177,
    regular valid179 exposed179 solve179,
    regular valid181 exposed181 solve181,
    regular valid231 exposed231 solve231,
    regular valid236 exposed236 solve236,
    regular valid239 exposed239 solve239,
    regular valid244 exposed244 solve244,
    regular valid251 exposed251 solve251,
    regular valid252 exposed252 solve252,
    regular valid253 exposed253 solve253,
    regular valid254 exposed254 solve254,
    regular valid256 exposed256 solve256,
    regular valid262 exposed262 solve262,
    regular valid265 exposed265 solve265,
    regular valid269 exposed269 solve269,
    regular valid276 exposed276 solve276,
    regular valid279 exposed279 solve279,
    regular valid280 exposed280 solve280,
    regular valid281 exposed281 solve281,
    regular valid282 exposed282 solve282,
    regular valid285 exposed285 solve285,
    regular valid286 exposed286 solve286,
    regular valid287 exposed287 solve287,
    regular valid288 exposed288 solve288,
    regular valid289 exposed289 solve289,
    regular valid290 exposed290 solve290,
    regular valid291 exposed291 solve291,
    regular valid292 exposed292 solve292,
    via_points valid293 exposed293 solve293 losses293,
    regular valid294 exposed294 solve294,
    regular valid295 exposed295 solve295,
    regular valid296 exposed296 solve296,
    regular valid297 exposed297 solve297,
    regular valid299 exposed299 solve299,
    via_points valid300 exposed300 solve300 losses300,
    regular valid301 exposed301 solve301,
    regular valid302 exposed302 solve302,
    regular valid303 exposed303 solve303,
    regular valid304 exposed304 solve304,
    regular valid305 exposed305 solve305, by simp⟩

theorem sparse_win (G : Graph) [DecidableRel G] (hl : ∀ a, ¬ G a a)
    (hc : ∀ a b, ReflTransGen G a b) (hn : (arcs G).card ≤ 8)
    (hm : HasK4Minor (underlyingUndir G)) (p : V → V → ℝ) (hp : Balanced G p)
    (hpos : ∀ a b, G a b → 0 < p a b) (hi : ∃ w, IndependentMatrix w p)
    (v : V → ℝ) (d : Edge → ℝ) : Wins G p v d := by
  obtain ⟨σ,es,he,hg⟩ := (classify G hl hc hn).resolve_left (fun h => h hm)
  have hpos' (a b) : graph es a b → 0 < reindex σ p a b := by
    rw [← hg]
    exact hpos _ _
  rcases List.mem_append.mp he with hs | hs
  · obtain ⟨w,hw⟩ := hi
    exact (singular es hs _ hpos' _ (independent_map σ hw)).elim
  have hq := circ_map σ hp
  apply (wins_iff σ p v d).mp
  rw [hg] at hq ⊢
  exact all_eligible es hs _ hq hpos' _ _

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive

module

public import FormalChemResearch.PerdewSunFx.Grid128

public section
namespace FormalChemResearch.PerdewSunFx.D128

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis

abbrev PanelEdge := ℕ × ℕ

@[expose] def center (e : PanelEdge) : ℤ := ((e.1+e.2:ℕ)/2^26:ℕ)
@[expose] def radius (e : PanelEdge) := (e.2-e.1)/2^26

@[expose] def read (xs : List ℤ) (i : ℕ) := xs[i]?.getD 0

@[expose] def next (e : PanelEdge) : ℤ → List ℤ → List ℤ → List ℤ
  | z, a::as, b::bs => ((center e * b + radius e * z)/16384 - a) :: next e b as bs
  | _, _, _ => []

@[expose] def cost (e : PanelEdge) (xs : List ℤ) :=
  61 + (radius e * (read xs 60).natAbs + 16383)/16384

structure RadialState where
  current : List ℤ
  after : List ℤ
  speed : ℕ
  error : ℕ
  ok : Bool

@[expose] def small (xs : List ℤ) := xs.all fun z => decide (z.natAbs ≤ 2^97)

@[expose] def advance (e : PanelEdge) (s : RadialState) : RadialState :=
  let d := s.speed + cost e s.after
  ⟨s.after,next e 0 s.current s.after,d,s.error + d,s.ok && small s.after⟩

@[expose] def states (e : PanelEdge) : ℕ → RadialState
  | 0 => ⟨2^79 :: List.replicate 60 0,
      2^64 * center e :: 2^64 * radius e :: List.replicate 59 0,0,0,true⟩
  | n+1 => advance e (states e n)

@[expose] def boundedRadial (e : PanelEdge) :=
  let s := states e 257
  s.ok && small s.after && s.error ≤ 2101268

theorem next_length (e : PanelEdge) (a b : List ℤ) (z : ℤ) :
    (next e z a b).length = min a.length b.length := by
  induction a generalizing z b with
  | nil => simp [next]
  | cons x xs ih =>
    cases b with
    | nil => simp [next]
    | cons y ys => simp [next,ih,Nat.succ_min_succ]

theorem state_length (e : PanelEdge) (n : ℕ) :
    (states e n).current.length = 61 ∧ (states e n).after.length = 61 := by
  induction n with
  | zero => simp [states]
  | succ n ih => simp [states,advance,next_length,ih]

@[expose] def lag (z : ℤ) (b : List ℤ) (i : ℕ) := read (z::b) i

theorem read_next (e : PanelEdge) (a b : List ℤ) (z : ℤ) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) :
    read (next e z a b) i =
      (center e * read b i + radius e * lag z b i)/16384 - read a i := by
  induction i generalizing a b z with
  | zero =>
    cases a <;> cases b <;> simp_all [read,lag,next]
  | succ i ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simpa only [next,read,lag,List.getElem?_cons_succ] using
          ih xs ys y (by simpa using ha) (by simpa using hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem first_radius : boundedRadial (0,71538049024) = true := by decide +kernel

end Axis
end FormalChemResearch.PerdewSunFx.D128

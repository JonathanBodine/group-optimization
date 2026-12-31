import GeneralDeltaIP.FlowSeries.Index

/-! # Keeping the cycle tails while replacing repeated moves by a common index -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

variable {V : Type} {f : E → Dart V} {a : E → G} {b : I → G} {p : I → E}

def mapArc (p : I → E) (e : I × Bool) : E × Bool := (p e.1,e.2)

omit [AddCommGroup G] in
theorem mapped {L : List (I × Bool)} {u v : State V}
    (h : Follows (gainLift (f ∘ p) b) u L v) :
    Follows (gainLift f a) u (L.map (mapArc p)) v := by
  induction L generalizing u with
  | nil => exact h
  | cons e L ih =>
    obtain ⟨t,g⟩ := h
    exact ⟨t,ih g⟩

def mappedCycle (f : E → Dart V) (a : E → G) (p : I → E)
    (C : SimpleCycle (gainLift (f ∘ p) b)) : SimpleCycle (gainLift f a) where
  start := C.start
  finish := C.finish
  arcs := C.arcs.map (mapArc p)
  follows := mapped C.follows
  closed := C.closed
  nonempty := by simp [C.nonempty]
  nodupVerts := by rw [List.map_map]; exact C.nodupVerts

omit [AddCommGroup G] in
theorem mapped_sum (f : E → Dart V) (a : E → G) (p : I → E)
    (L : List (SimpleCycle (gainLift (f ∘ p) b))) (w : E → ℤ) :
    (((L.map (mappedCycle f a p)).flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
    ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w (p e.1)).sum := by
  induction L with
  | nil => rfl
  | cons C L ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    congr 1
    simp [mappedCycle,List.map_map,Function.comp_def,mapArc]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

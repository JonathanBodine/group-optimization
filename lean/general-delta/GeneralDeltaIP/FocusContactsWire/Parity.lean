import GeneralDeltaIP.FocusWire.Basic
import GeneralDeltaIP.Binary.Duality

/-! # Cancellation of the two endpoint contributions of each wire -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

/-- Use the local flow at a selected vertex, where it has zero balance. -/
def localFlow (G : Ends M V) (H : Set V) (x : (V ⊕ M) → Bits M) (v : V) : Bits M :=
  if v ∈ H then x (.inl v) else values (first G H) x

omit [Fintype M] in
private theorem term (i : M) (v : V) :
    G.diff (Pi.single v 1) i * localFlow G H x v i =
      (if G.head i = v then x (last G H i) i else 0) -
      (if G.tail i = v then x (first G H i) i else 0) := by
  change ((Pi.single v 1 : Bits V) (G.head i) - (Pi.single v 1 : Bits V) (G.tail i)) * _ = _
  rw [sub_mul]
  congr 1
  · by_cases h : G.head i = v
    · subst v
      by_cases hv : G.head i ∈ H
      · simp [localFlow,last,owner,hv]
      simp [localFlow,last,first,owner,hv,values]
    simp [h]
  · by_cases h : G.tail i = v
    · subst v
      by_cases hv : G.tail i ∈ H
      · simp [localFlow,first,owner,hv]
      simp [localFlow,hv,values]
    simp [h]

theorem parity [Fintype V] (G : Ends M V) (H : Set V)
    (flows : ∀ c, x c ∈ dual (tension G)) : ∑ j, test G H x j = 0 := by
  have vertex (v : V) : test G H x (.inl v) = G.diff (Pi.single v 1) ⬝ᵥ localFlow G H x v := by
    rw [test_vertex,localFlow]
    split
    · exact (mem_dual.mp (flows (.inl v)) _ ⟨_,rfl⟩).symm
    rfl
  rw [Fintype.sum_sum_type]
  simp only [vertex,dotProduct,term,test_edge]
  rw [sum_comm,← sum_add_distrib]
  exact sum_eq_zero fun i _ ↦ by simp [sum_sub_distrib]

end Wire

end GroupOptimization.GeneralDeltaIP.Focus

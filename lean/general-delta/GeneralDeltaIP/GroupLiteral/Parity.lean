import GeneralDeltaIP.GroupLiteral.Basic

/-! # Subset parity as a function of its truth table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {M : Type} [Fintype M] {F G : Set M}

theorem add_parity {H : Set M}
    (h : ∀ a : M, a ∈ H ↔ ¬(a ∈ F ↔ a ∈ G)) (z : Bits M) :
    parity H z = parity F z + parity G z := by
  have dec : z = ∑ a, Pi.single a (z a) := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i,Pi.single_eq_same]
    · exact fun a _ ne ↦ Pi.single_eq_of_ne ne.symm _
    simp
  rw [dec,map_sum,map_sum,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [parity_single,parity_single,parity_single]
  by_cases ha : a ∈ F <;> by_cases hb : a ∈ G <;> simp [h,ha,hb,double_zero]

theorem parity_diff (h : F ⊆ G) (z : Bits M) :
    parity (G \ F) z = parity G z + parity F z := by
  refine add_parity (fun a ↦ ?_) z
  rw [Set.mem_sdiff]
  specialize @h a
  tauto

theorem parity_delta (F G : Set M) (z : Bits M) :
    parity (symmDiff F G) z = parity F z + parity G z := by
  refine add_parity (fun a ↦ ?_) z
  change (a ∈ F ∧ a ∉ G ∨ a ∈ G ∧ a ∉ F) ↔ _
  tauto

end GroupOptimization.GeneralDeltaIP.Relations

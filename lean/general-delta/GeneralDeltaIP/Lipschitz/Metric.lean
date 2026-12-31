import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.Binary.Duality

/-! # One-row estimates imply a common-label Lipschitz law

Adding generators handles inclusions in the increasing direction.
Duality handles the decreasing direction. The path through the
intersection then costs exactly the sum of the two codimensions.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary Module Submodule

variable {ι : Type} [Fintype ι] (f : Submodule (ZMod 2) (ι → ZMod 2) → ℕ)

private theorem increase (hstep : ∀ U v, v ∉ U → f (U ⊔ span (ZMod 2) {v}) ≤ f U + 1)
    (n : ℕ) {U V : Submodule (ZMod 2) (ι → ZMod 2)} (h : U ≤ V)
    (hd : finrank (ZMod 2) V ≤ finrank (ZMod 2) U + n) : f V ≤ f U + n := by
  induction n generalizing U with
  | zero =>
    rw [Nat.add_zero] at hd ⊢
    rw [Submodule.eq_of_le_of_finrank_le h hd]
  | succ n ih =>
    by_cases he : V ≤ U
    · rw [le_antisymm h he]
      exact Nat.le_add_right _ _
    obtain ⟨v, hv, hn⟩ := Set.not_subset.mp he
    have hl : U ⊔ span (ZMod 2) {v} ≤ V :=
      sup_le h ((span_singleton_le_iff_mem v V).mpr hv)
    have heq := finrank_sup_span_singleton (show v ∉ U from hn)
    have hrec := ih hl (by omega)
    have := hstep U v hn
    omega

theorem lipschitz_of_insert
    (hstep : ∀ U v, v ∉ U → f (U ⊔ span (ZMod 2) {v}) ≤ f U + 1)
    (hdual : ∀ U, f (dual U) = f U) (U W : Submodule (ZMod 2) (ι → ZMod 2)) :
    f U ≤ f W + codimSum U W := by
  have h₁ := increase f hstep (deficit U W) (inf_le_left : U ⊓ W ≤ U)
    (by unfold deficit; omega)
  have h₂ := increase f hstep (deficit W U) (dual_antitone (inf_le_right : U ⊓ W ≤ W))
    (by
      have := finrank_add_finrank_dual W
      have := finrank_add_finrank_dual (U ⊓ W)
      rw [deficit, inf_comm W U]
      omega)
  rw [hdual, hdual] at h₂
  unfold codimSum
  omega

end GroupOptimization.GeneralDeltaIP.Triangular

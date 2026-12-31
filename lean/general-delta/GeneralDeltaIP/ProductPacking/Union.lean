import GeneralDeltaChallenges.ProductPacking

/-!
# Combining two fractional packing bounds

Assign each witness in the overlap to the first class. Nonnegativity
of the vectors ensures that each subfamily respects the original load
bounds, even if the ambient predicates also admit signed vectors.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

variable {N b c : ℕ} {P Q : (Fin N → ℤ) → Prop}

/-- A nonnegative family may be restricted to any portion covered by `P`. -/
theorem Packed.restrict (hp : Packed P b) {I : Type} [Fintype I]
    {x : I → Fin N → ℤ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i a, 0 ≤ x i a)
    (cap : ∀ a, ∑ i, w i * (x i a : ℝ) ≤ 1) (S : Finset I)
    (good : ∀ i ∈ S, P (x i)) : ∑ i ∈ S, w i ≤ b := by
  rw [← sum_attach S w]
  refine hp (fun i : S ↦ x i) (fun i ↦ w i) (fun i ↦ good i i.property)
    (fun i ↦ hw i) (fun a ↦ ?_)
  let cost (i : I) := w i * (x i a : ℝ)
  change (∑ i ∈ S.attach, cost i.val) ≤ 1
  rw [sum_attach]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans (cap a)
  exact fun i _ _ ↦ mul_nonneg (hw i) (by exact_mod_cast hx i a)

theorem packed_union_nonneg (hp : Packed P b) (hq : Packed Q c) :
    Packed (fun x ↦ (P x ∨ Q x) ∧ ∀ a, 0 ≤ x a) (b + c) := by
  classical
  intro I _ x w good hw cap
  have hx (i) := (good i).2
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ P (x i)), Nat.cast_add]
  exact add_le_add (hp.restrict hw hx cap _ (fun _ h ↦ (mem_filter.mp h).2))
    (hq.restrict hw hx cap _ (fun i h ↦ (good i).1.resolve_left (mem_filter.mp h).2))

theorem packed_union (hp : Packed P b) (hq : Packed Q c)
    (nonneg : ∀ x, P x ∨ Q x → ∀ a, 0 ≤ x a) :
    Packed (fun x ↦ P x ∨ Q x) (b + c) := by
  intro I _ x w good
  exact packed_union_nonneg hp hq x w (fun i ↦ ⟨good i, nonneg _ (good i)⟩)

end GroupOptimization.GeneralDeltaIP.Gain

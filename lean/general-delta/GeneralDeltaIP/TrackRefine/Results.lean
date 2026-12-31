import GeneralDeltaChallenges.TrackRefinement

/-! # Refinement by gap comparisons -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset
open scoped Classical

private def code {K : Type} {n : ℕ} (H : K → Set (Fin (n+1))) (a : K) (i : Fin (n+1)) :
    Σ k : K, ↥(H k) → Bool :=
  ⟨a, fun t ↦ decide (i < t.val)⟩

private theorem code_eq {K : Type} {n : ℕ} (H : K → Set (Fin (n+1))) {a b : K}
    (eq : a = b) (i j : Fin (n+1)) :
    code H a i = code H b j ↔ ∀ t ∈ H a, i < t ↔ j < t := by
  subst b
  simp [code, funext_iff, Subtype.forall]

theorem refineLists : Refine := by
  intro R C S T K _ A n L H r bound
  let J := Σ a : K, ↥(H a) → Bool
  let M : Plan A J n :=
    { place := fun i ↦ code H (L.place i) (L.pos i)
      pos := L.pos
      gap := fun a ↦ L.gap a.1
      base := fun a ↦ L.base a.1
      distinct := fun i j eq ↦ L.distinct i j (congrArg Sigma.fst eq)
      read := fun a i j eq ↦ L.read a.1 i j (congrArg Sigma.fst eq) }
  refine ⟨J, inferInstance, M, Sigma.fst, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun i j eq ↦ code_eq H eq (L.pos i) (L.pos j)⟩
  unfold J
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : K, 2^r := by
      apply sum_le_sum
      intro a _
      rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact Nat.pow_le_pow_right (by decide) (bound a)
    _ = _ := by simp

end GroupOptimization.GeneralDeltaIP.Track

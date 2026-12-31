import GeneralDeltaChallenges.PairDualBound

/-! # Counting the two-sided error patterns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem oppositeBreaks : Opposite := by
  intro n M
  let f (e : Fin n × Bool) := (e.1,!e.2)
  have invol : Involutive f := by intro i; simp [f]
  have same (i : Fin n × Bool) : i ∈ breaks (opposite M) ↔ f i ∈ breaks M := by
    simp [breaks,adjacent,opposite,switchSide,f]
  apply le_antisymm
  · exact Set.ncard_le_ncard_of_injOn f (fun i ↦ (same i).mp) invol.injective.injOn
  apply Set.ncard_le_ncard_of_injOn f _ invol.injective.injOn
  intro i hi
  exact (same _).mpr (by rw [invol]; exact hi)

theorem dotCount : DotCount := by
  intro I J _ _ A
  let F : Bits (Set.range A) → Bits I := fun x i ↦ x ⟨A i,i,rfl⟩
  have sub : Set.range (fun x i ↦ A i ⬝ᵥ x) ⊆ Set.range F := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun v ↦ v.val ⬝ᵥ x,rfl⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  have bd : Nat.card ↥(Set.range F) ≤ Nat.card (Bits (Set.range A)) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization F) Set.rangeFactorization_surjective
  simpa [Nat.card_eq_fintype_card,Bits,Fintype.card_fun,ZMod.card] using bd

end GroupOptimization.GeneralDeltaIP.PairDual

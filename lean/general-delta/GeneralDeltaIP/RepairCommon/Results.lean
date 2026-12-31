import GeneralDeltaChallenges.RepairPredict
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import Mathlib.Combinatorics.Pigeonhole

/-! # Finding a large family with a common prediction -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Finset
open scoped Classical

theorem equalClass : EqualClass := by
  intro I J _ _ f T A b many
  let read (j : J) : A → ZMod 2 := fun a ↦ f j a
  have bound : (univ : Finset (A → ZMod 2)).card * b < T.toFinset.card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← Set.ncard_coe_finset, Set.coe_toFinset]
    exact many
  obtain ⟨v, _, large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := read) (fun _ _ ↦ mem_univ _) bound
  let S := T.toFinset.filter (fun j ↦ read j = v)
  have info (j : J) (hj : j ∈ S) : j ∈ T ∧ read j = v := by
    obtain ⟨mem, eq⟩ := mem_filter.mp hj
    exact ⟨Set.mem_toFinset.mp mem, eq⟩
  refine ⟨↑S, fun j hj ↦ (info j hj).1, by rw [Set.ncard_coe_finset]; exact large, ?_⟩
  intro i hi j hj e he
  exact congrFun ((info i hi).2.trans (info j hj).2.symm) ⟨e, he⟩

private theorem squareCard {I J : Type} [Fintype I] {f : J → Bits I} {R : Set J}
    {A : Set I} (sq : Square f R A) : A.ncard = R.ncard :=
  ((rankRules _ _).2.1.mp sq.1.2).symm.trans (((rankRules _ _).1.mp sq.1.1).trans sq.2)

theorem commonPrediction_of_two (p : TwoPredictions) : CommonPrediction := by
  intro I J _ _ f T C n b limit many
  obtain ⟨R, A, B, twin, predict⟩ := p f T C
  have small := limit R A B twin
  have bound : (A ∪ B).ncard ≤ 2*n := by
    rw [Set.ncard_union_eq twin.apart, squareCard twin.first, squareCard twin.second]
    omega
  have enough : 2^(A ∪ B).ncard * (2*b) < (T \ R).ncard := by
    have count := Set.ncard_sdiff_add_ncard_of_subset twin.sub
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) bound))
    rw [pow_succ, Nat.mul_assoc] at many
    omega
  obtain ⟨S, sub, big, same⟩ := equalClass f _ _ _ enough
  let L (D : Set I) := {i ∈ S | ∃ y ∈ rows f R, predicts (C \ (A ∪ B)) D (f i) y}
  have cover : S ⊆ L A ∪ L B := by
    intro i hi
    obtain ⟨y, hy, a | b⟩ := predict i (sub hi)
    · exact .inl ⟨hi, y, hy, a⟩
    exact .inr ⟨hi, y, hy, b⟩
  have pick : ∃ D ⊆ A ∪ B, sees (rows f R) D ∧ b < (L D).ncard := by
    by_cases h : b < (L A).ncard
    · exact ⟨A, Set.subset_union_left, twin.first.1.1, h⟩
    have card := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    exact ⟨B, Set.subset_union_right, twin.second.1.1, by omega⟩
  obtain ⟨D, inc, detect, large⟩ := pick
  obtain ⟨i, hi⟩ := (Set.ncard_pos (L D).toFinite).mp ((Nat.zero_le _).trans_lt large)
  obtain ⟨y, hy, agree, _⟩ := hi.2
  have matchY (j) (hj : j ∈ L D) (e) (he : e ∈ D) : f j e = y e :=
    (same j hj.1 i hi.1 e (inc he)).trans (agree e he)
  refine ⟨R, A, B, twin, L D, fun _ h ↦ sub h.1, large, y, hy, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨z, hz, matchZ, cost⟩ := hj.2
    have eq := detect.agree hz hy fun e he ↦ (matchZ e he).symm.trans (matchY j hj e he)
    exact eq ▸ cost
  · exact fun j hj k hk ↦ same j hj.1 k hk.1
  intro j hj zero
  exact detect y hy fun e he ↦ (matchY j hj e he).symm.trans (zero e (inc he))

end GroupOptimization.GeneralDeltaIP.PairRepair

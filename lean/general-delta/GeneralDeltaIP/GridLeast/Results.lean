import GeneralDeltaChallenges.GridLinks
import GeneralDeltaIP.Width.Basic
import GeneralDeltaIP.Minors.Basic

/-! # Width forced by linked terminals and minimization over coordinate minors -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary

/-- When more than `3w` terminals are present, every subtree contains at
most `w` of them. Its children together contain at most `2w`, leaving more
than `w` outside, so the cut bound forces the claim. -/
private theorem few {K E : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {T S : Set E} {w : ℕ} (two : 2 ≤ T.ncard) (linked : FullyLinked U T)
    (large : 3 * w < T.ncard) (tree : Layout U w S) : (T ∩ S).ncard ≤ w := by
  have test (X : Set E) (cut : cutOrder U X ≤ w) :
      min (T ∩ X).ncard (T \ X).ncard ≤ w := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (linked X).trans cut
  induction tree with
  | @leaf S size cut =>
    rw [Nat.card_coe_set_eq] at size
    have a := (Set.ncard_le_ncard (Set.inter_subset_right (s := T))).trans size
    have b := test S cut
    have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
    omega
  | @fork S R _ _ _ cut left right =>
    have a : (T ∩ (S ∪ R)).ncard ≤ (T ∩ S).ncard + (T ∩ R).ncard := by
      rw [Set.inter_union_distrib_left]
      exact Set.ncard_union_le _ _
    have b := test (S ∪ R) cut
    have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard T (S ∪ R)
    omega

theorem linkedLower : LinkedLower := by
  intro K E _ _ U T two linked
  rw [Nat.card_coe_set_eq] at two ⊢
  by_contra! large
  have h := few two linked large (branchAtMost_width U)
  rw [Set.inter_univ] at h
  omega

theorem smallestLinked : SmallestLinked := by
  classical
  intro K E _ _ U T linked
  let P (n : ℕ) := ∃ (F : Type) (_ : Fintype F) (V : Submodule K (F → K)) (R : Set F),
    Minor U V ∧ Nat.card R = Nat.card T ∧ FullyLinked V R ∧ Nat.card F = n
  have ex : ∃ n, P n := ⟨_, E, inferInstance, U, T, .refl, rfl, linked, rfl⟩
  obtain ⟨F, inst, V, R, sub, card, link, size⟩ := Nat.find_spec ex
  refine ⟨F, inst, V, R, sub, card, ⟨link, ?_⟩⟩
  intro G g W A h eq ha
  exact size.trans_le (Nat.find_min' ex ⟨G,g,W,A,sub.trans h,eq.trans card,ha,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Grid

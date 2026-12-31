import GeneralDeltaChallenges.ProfileDegree
import GeneralDeltaIP.ProfileBasis.Results
import GeneralDeltaIP.MixedDifference.Support

/-! # Reading a coefficient by removing minimal profiles

Use triangular expansion with coefficients supported on upsets. Among the
upsets below S, only S itself meets all its generating profiles. The sieve
therefore reads the coefficient of S even when its generators are few.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K]
  {R : Finset (Finset V)} {S J : Finset V} {f : Finset V → K}

private def weight (R : Finset (Finset V)) (f : Finset V → K) (S : Finset V) : K :=
  if Up R S then f S - ∑ T ∈ (S.powerset.erase S).attach, weight R f T.1 else 0
termination_by S.card
decreasing_by
  obtain ⟨hne, hs⟩ := mem_erase.mp T.property
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)

private theorem weight_up (h : weight R f S ≠ 0) : Up R S := by
  by_contra hn
  exact h (by rw [weight, ite_eq_right hn])

private theorem evaluate_weight (f : Finset V → K) (hs : Up R S) :
    evaluate (weight R f) S = f S := by
  unfold evaluate
  rw [← add_sum_erase _ _ (mem_powerset_self S), weight, ite_eq_left hs,
    sum_attach, sub_add_cancel]

private theorem read_weight (f : Finset V → K) (hs : Up R S) (hj : J ⊆ S)
    (lo : ∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x)
    (gen : ∀ U, Up R U → (S ⊆ U ↔ J ⊆ U)) :
    sieve f J S (profile R) = weight R f S := by
  have e : sieve f J S (profile R) = sieve (evaluate (weight R f)) J S (profile R) := by
    apply alternating_congr
    intro A ha
    exact (evaluate_weight f (hs.remove_profiles (fun j h ↦ lo j (ha h)))).symm
  have hit : Hits J (profile R) S :=
    fun j h ↦ ⟨j, hj h, self_mem_profile (hs.1 (hj h))⟩
  rw [e, sift, sum_eq_single_of_mem S (mem_powerset_self S), ite_eq_left hit]
  intro U hu ne
  split
  · next hh =>
      by_contra hn
      have up := weight_up hn
      apply ne
      refine Subset.antisymm (mem_powerset.mp hu) ((gen U up).mpr ?_)
      intro j h
      obtain ⟨x, hx, hxj⟩ := hh j h
      exact up.2 x hx j (mem_profile.mp hxj).2.2
  · rfl

theorem profileDegree : ProfileDegree := by
  intro V K _ _ _ R B d f _ hf
  apply or_iff_not_imp_right.mpr
  intro no
  have small : ∀ S ∈ B.powerset, ∃ g : Finset V → K, Degree d g ∧
      ∀ U, Up R U → g U = if S ⊆ U then weight R f S else 0 := by
    intro S hs
    by_cases zero : weight R f S = 0
    · exact ⟨_, Degree.const 0, fun U _ ↦ by simp [zero]⟩
    have up := weight_up zero
    obtain ⟨J, hj, _, sep, lo, _, gen⟩ := profileBasis up
    have diff : sieve f J S (profile R) ≠ 0 := by
      rw [read_weight f up hj lo gen]
      exact zero
    have bound : J.card ≤ d := by
      by_contra! big
      have apart : Apart J (profile R) :=
        fun i hi j hj' ne ↦ profile_disjoint (fun p ↦ ne (sep i hi j hj' p))
      have le : J.card ≤ d + 1 := le_of_not_gt fun h ↦ diff (extraSlot hf h apart)
      exact no ⟨S, J, up, mem_powerset.mp hs, hj, le.antisymm big, sep, diff⟩
    refine ⟨fun U ↦ if J ⊆ U then weight R f S else 0, localDegree J _ bound ?_, ?_⟩
    · intro X Y h
      have e : J ⊆ X ↔ J ⊆ Y :=
        ⟨fun hx i hi ↦ (h i hi).mp (hx hi), fun hy i hi ↦ (h i hi).mpr (hy hi)⟩
      simp only [e]
    intro U hu
    simp only [gen U hu]
  choose! g hg ev using small
  refine ⟨_, Degree.sum (s := B.powerset) (f := g) hg, ?_⟩
  intro X hx sub
  have eq : B.powerset.filter (· ⊆ X) = X.powerset := by
    ext T
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h ↦ h.trans sub
  rw [sum_congr rfl (fun S hs ↦ ev S hs X hx), ← sum_filter, eq]
  exact evaluate_weight f hx

end GroupOptimization.GeneralDeltaIP.PolyHit

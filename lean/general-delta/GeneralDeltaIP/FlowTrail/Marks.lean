import GeneralDeltaChallenges.FlowTrail

/-! # Balanced proper subcollections lose at least one attainable mark -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

variable [AddCommGroup G] {D : I → V → ℤ}

def marks (D : I → V → ℤ) (γ : I → G) (S : Finset I) : Finset G :=
  (S.powerset.filter fun U ↦ (∑ i ∈ U, D i) = 0).image fun U ↦ ∑ i ∈ U, γ i

theorem marks_pos (D : I → V → ℤ) (γ : I → G) (S : Finset I) :
    0 < (marks D γ S).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image_of_mem _ (show ∅ ∈ S.powerset.filter (fun U ↦ (∑ i ∈ U, D i) = 0)
    by simp)⟩

theorem Thin.hereditary (h : Thin D γ S) (sub : T ⊆ S) : Thin D γ T :=
  fun U hu ↦ h U (hu.trans sub)

theorem Thin.strict (h : Thin D γ S) (fl : ∑ i ∈ S, D i = 0) (sub : T ⊂ S) :
    (marks D γ T).card < (marks D γ S).card := by
  refine card_lt_card ⟨image_mono _ (filter_subset_filter _ (powerset_mono.mpr sub.1)),?_⟩
  intro bad
  have mem : (∑ i ∈ S, γ i) ∈ marks D γ S :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fl⟩)
  obtain ⟨U,hu,eq⟩ := mem_image.mp (bad mem)
  obtain ⟨a,b⟩ := mem_filter.mp hu
  have ut := mem_powerset.mp a
  have us := ut.trans sub.1
  have he := h (S \ U) sdiff_subset (by rw [sum_sdiff_eq_sub us,fl,b,sub_self])
    (by rw [sum_sdiff_eq_sub us,eq,sub_self])
  exact sub.2 ((sdiff_eq_empty_iff_subset.mp he).trans ut)

theorem Thin.few_zero [Fintype G] (h : Thin D γ S) (zero : ∀ i ∈ S, D i = 0) :
    S.card < Fintype.card G := by
  suffices ∀ T ⊆ S, T.card < (marks D γ T).card from
    (this S (Subset.refl _)).trans_le (card_le_univ _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ ↦ marks_pos _ _ _
  | @insert j T hj ih =>
    intro sub
    have lt := (h.hereditary sub).strict (sum_eq_zero fun i hi ↦ zero i (sub hi))
      (ssubset_insert hj)
    have sm := ih (subset_trans (subset_insert _ _) sub)
    rw [card_insert_of_notMem hj]
    omega

end GroupOptimization.GeneralDeltaIP.Flow.Trail

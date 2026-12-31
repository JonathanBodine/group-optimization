import GeneralDeltaChallenges.ForestLimits
import GeneralDeltaIP.ForestResolve.Results

/-! # Recovering the required terminals directly from each column -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift
open scoped Classical

theorem limits_iff : Limits := by
  intro V _ T u S sub K
  have unique {x y} (hx : x ∈ S) (hy : y ∈ S) (le : T.ht x ≤ T.ht y)
      (ge : T.ht y ≤ T.ht x) : x = y := by
    by_contra ne
    exact (T.depth (T.chain (sub hx) (sub hy) le) ne).not_ge ge
  constructor
  · rintro (emp | ⟨⟨x,hx,kx,high⟩,⟨y,hy,ky,low⟩⟩) t ht
    · simp [limits,emp] at ht
    rcases ht with ⟨h,top⟩ | ⟨v,hv,rfl,bot⟩
    · rwa [unique h hx (high _ h) (top _ hx)]
    rwa [unique hv hy (bot _ hy) (low _ hv)]
  intro all
  rcases S.eq_empty_or_nonempty with emp | live
  · exact Or.inl emp
  obtain ⟨x,hx,high⟩ := Set.exists_max_image S T.ht S.toFinite live
  obtain ⟨y,hy,low⟩ := Set.exists_min_image S T.ht S.toFinite live
  exact Or.inr ⟨⟨x,hx,all x (Or.inl ⟨hx,high⟩),high⟩,
    ⟨y,hy,all _ (Or.inr ⟨y,hy,rfl,low⟩),low⟩⟩

theorem slice_iff : Slice := by
  intro V _ T K r R u v b c
  have both (S U : Set V) (hs : S ⊆ T.P u) (hu : U ⊆ T.P v) :
      T.blocks K S ∧ T.blocks K U ↔
        ∀ t, limits T S t ∨ limits T U t → t ∈ K := by
    rw [limits_iff T u S hs K,limits_iff T v U hu K]
    exact ⟨fun h t p ↦ p.elim (h.1 t) (h.2 t),
      fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht),fun t ht ↦ h t (Or.inr ht)⟩⟩
  by_cases h : ForestLift.opposite R b c
  · simp only [cleanColumn,slice,ite_eq_left h]
    exact both _ _ (fun _ ht ↦ ht.1.1) (fun _ ht ↦ ht.1.1)
  simp only [cleanColumn,slice,ite_eq_right h]
  exact both _ _ Set.inter_subset_left Set.inter_subset_left

theorem canonical : Canonical := by
  intro V I _ _ d T C close
  obtain ⟨K,small,ok⟩ := screen T C close
  constructor
  · refine (card_le_card (show marks T C ⊆ K from ?_)).trans small
    intro t ht
    simp only [marks,mem_filter,mem_univ,true_and] at ht
    obtain ⟨e,he⟩ := ht
    exact (slice_iff T K _ _ _ _ _ _).mp (ok e) t he
  intro e
  apply (slice_iff T _ _ _ _ _ _ _).mpr
  intro t ht
  simp only [marks,mem_filter,mem_univ,true_and]
  exact ⟨e,ht⟩

end GroupOptimization.GeneralDeltaIP.ForestCode

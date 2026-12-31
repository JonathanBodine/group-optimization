import GeneralDeltaChallenges.PrefixRank
import GeneralDeltaIP.LaminarRestore.Results

/-! # Correcting the exceptional columns at a cost of one per column -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Relations Block PairRepair Laminar.RestoreProof

theorem extra : Extra := by
  rintro I J _ _ f B k ⟨V,rank,fit⟩
  refine ⟨V ⊔ center (⊤ : Space I) Bᶜ,rank_sum le_rfl rank (supported B),?_⟩
  intro j hj
  obtain ⟨x,hx,few⟩ := fit j hj
  let y := B.indicator (f j - x)
  have hy : y ∈ center (⊤ : Space I) Bᶜ :=
    mem_cut.mpr ⟨trivial,fun _ off ↦ Set.indicator_of_notMem off _⟩
  refine ⟨x + y,Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
  unfold wt
  unfold size at few
  refine (Set.ncard_le_ncard ?_).trans few
  intro i hi
  rw [← sub_sub] at hi
  by_cases h : i ∈ B
  · simp [y,h] at hi
  · exact ⟨by simpa [y,h] using hi,h⟩

end GroupOptimization.GeneralDeltaIP.PrefixTest

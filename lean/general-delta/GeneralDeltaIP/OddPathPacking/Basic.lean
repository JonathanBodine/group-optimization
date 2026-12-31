import GeneralDeltaChallenges.OddPathPacking
import GeneralDeltaIP.TracePairs.Results

/-! # From Tutte barriers and port traces to odd terminal paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Function DirectedPaths
open scoped Classical

theorem oddPathPacking_of_barrier (matchings : MatchBarrier) (size : BarrierSize)
    (block : BlocksPaths) : OddPathPacking := by
  intro V I _ f D display S k sheet
  by_cases few : S.card < 2*k
  · right
    refine ⟨sites S,lt_of_le_of_lt card_image_le few,?_⟩
    rintro L ⟨_,_,h,start,_⟩ dis
    exact disjoint_left.mp dis (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨L.head h,List.head_mem h,rfl⟩)) (mem_image_of_mem _ start)
  let d := S.card - 2*k
  have inv : Involutive (mate (V := V)) := fun x ↦ by simp [mate]
  have symm : ∀ ⦃x y⦄, Edge D x y → Edge D y x := by
    rintro x y (rfl|adj)
    · exact .inl (inv x).symm
    have := display.2 adj
    rw [inv] at this
    exact .inr this
  have even : Even ((available S).card + d) := by
    have count := card_le_univ S
    rw [Fintype.card_prod,Fintype.card_bool] at count
    rw [available,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inv.injective,
      card_univ,Fintype.card_prod,Fintype.card_bool]
    exact ⟨Fintype.card V - k,by unfold d; omega⟩
  rcases matchings _ symm _ d even with ⟨X,sub,bound,matched⟩|⟨X,B,barrier,large⟩
  · left
    obtain ⟨n,P,num,paths,apart⟩ := tracePairs f D display S X sheet sub (by
      convert matched using 1
      ext i
      simp)
    have enough : k ≤ n := by unfold d at bound; omega
    exact ⟨P ∘ Fin.castLE enough,fun i ↦ paths _,fun _ _ ne ↦
      apart (fun eq ↦ ne (Fin.ext (congrArg (@Fin.val n) eq)))⟩
  right
  obtain ⟨Y,chosen,bound⟩ := size D S X B sheet barrier
  exact ⟨_,by unfold d at large; omega,block D S _ Y sheet sdiff_subset chosen⟩

end GroupOptimization.GeneralDeltaIP.Flow

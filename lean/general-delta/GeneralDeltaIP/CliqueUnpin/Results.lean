import GeneralDeltaChallenges.CliqueDisplay
import GeneralDeltaIP.CliqueLift.Results
import GeneralDeltaIP.ZeroExtend.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Pinning and releasing coordinates on the original label set -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Module Binary Cap Saturation Block
open scoped Classical

private theorem padded_reduction {E : Type} [Fintype E] (S : Set E) [Fintype S]
    (L : Submodule ℚ (S → ℚ)) :
    modTwo (padded S L) = cutSum S (modTwo L) ⊥ := by
  have le := modTwo_le_cutSum_project (padded S L) S
  have zero : modTwo (⊥ : Submodule ℚ (↥(Sᶜ) → ℚ)) = ⊥ := by
    rw [← Submodule.finrank_eq_zero,finrank_modTwo,finrank_bot]
  rw [project_padded,project_padded_compl,zero] at le
  apply Submodule.eq_of_le_of_finrank_eq le
  rw [finrank_modTwo,padded,finrank_cutSum,finrank_cutSum,finrank_modTwo,
    finrank_bot,finrank_bot]

theorem pinCap : PinCap := by
  rintro E _ _ D P ⟨L,cap,rfl⟩
  obtain ⟨M,bound,eq⟩ := Lifting.pin L Pᶜ
  refine ⟨padded Pᶜ M,(padded_eq Pᶜ M).1.trans_le (bound.trans cap),?_⟩
  rw [padded_reduction,eq,← Wing.Cost.center_eq,compl_compl]

theorem unpinCost : UnpinCost := by
  rintro E _ U Q e b l ⟨C,M,ic,im,tag,A,W,f,le,cost,eq,cells,marked⟩
  have small : center U {e} ≤ U := inf_le_left
  refine ⟨C,M,ic,im,tag,A,W,f,le.trans small,?_,eq,cells,marked⟩
  have one : distance U (center U {e}) ≤ 1 := by
    rw [distance_comm,distance_of_le small,center,
      ← finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) {e}),Nat.add_sub_cancel]
    apply (Submodule.finrank_le _).trans
    simp
  exact (distance_triangle U (center U {e}) W).trans ((Nat.add_le_add one cost).trans_eq
    (Nat.add_comm _ _))

end GroupOptimization.GeneralDeltaIP.Clique

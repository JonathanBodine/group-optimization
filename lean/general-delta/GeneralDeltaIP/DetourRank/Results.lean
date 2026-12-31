import GeneralDeltaChallenges.DetourReduce
import GeneralDeltaIP.DetourTwo.Results
import GeneralDeltaIP.RationalWallComplete.Results
import GeneralDeltaIP.RationalWallLoss.Results

/-! # Projection rank for the rational model and the missing edge -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Module Binary Saturation Subdivision Replication Relations Switch RationalWall
open scoped Classical

theorem modelRank : ModelRank := by
  intro E V I _ _ _ a z e C d bypass neutral cap
  let L := model a z e C
  let f := (Sum.inl : Others e → Others e ⊕ I)
  have image : copies L f = tension ℚ (rest e a) (rest e z) := by
    ext y
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  have ker : L ⊓ LinearMap.ker (read ℚ f) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro y ⟨hy,zero⟩
    exact determined a z e C bypass neutral y hy (fun i ↦ congrFun (LinearMap.mem_ker.mp zero) i)
  have dim := finrank_map_add_finrank_inf_ker L (read ℚ f)
  rw [ker,finrank_bot,add_zero] at dim
  let U := modTwo L
  let G := tension (ZMod 2) (rest e a) (rest e z)
  have same : modTwo (copies L f) = G := by rw [image,tensionReduction]
  have rank : finrank (ZMod 2) U = finrank (ZMod 2) G := by
    rw [← same,finrank_modTwo,finrank_modTwo]
    exact dim.symm
  obtain ⟨le,loss⟩ := projectionLoss L f Sum.inl_injective
  rw [same] at le loss
  have bound : distance (U.map (phys (Others e) I)) G ≤ Nat.log 2 d :=
    loss.trans (Nat.log_mono_right cap)
  refine ⟨rank,bound,?_⟩
  have sub : U.map (phys (Others e) I) ≤ G := le
  have count := finrank_map_add_finrank_inf_ker U (phys (Others e) I)
  rw [distance_of_le sub,← rank,← count,Nat.add_sub_cancel_left] at bound
  exact bound

theorem reinsert : Reinsert := by
  intro E V I _ a z e A
  ext y
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,by funext i; cases i <;> rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,by funext i; cases i <;> rfl⟩

end GroupOptimization.GeneralDeltaIP.Detour

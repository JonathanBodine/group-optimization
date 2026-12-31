import GeneralDeltaIP.Sum.Regular

/-! # Subadditivity of binary distance to regularity

This is the direct-sum comparison used in the descent of c388fcad589b5103.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

/-- Change one factor at a time, leaving the other factor fixed. -/
theorem distance_directSum_le (U U' : Submodule K (ι → K)) (V V' : Submodule K (κ → K)) :
    distance (directSum U V) (directSum U' V') ≤ distance U U' + distance V V' := by
  rw [directSum_eq_map_prod,directSum_eq_map_prod]
  apply (distance_map_le _ _ _).trans
  simpa only [distance_prod_right,distance_prod_left] using
    distance_triangle (U.prod V) (U'.prod V) (U'.prod V')

theorem regularDistance_directSum_le (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    regularDistance (directSum U V) ≤ regularDistance U + regularDistance V := by
  obtain ⟨X,hX,hUX⟩ := exists_closest U
  obtain ⟨Y,hY,hVY⟩ := exists_closest V
  rw [← hUX,← hVY]
  exact ((hX.directSum hY).bound _).trans (distance_directSum_le _ _ _ _)

theorem regularDistance_cutSum_le (S : Set ι) (X : Submodule (ZMod 2) (S → ZMod 2))
    (Y : Submodule (ZMod 2) (↥(Sᶜ) → ZMod 2)) :
    regularDistance (cutSum S X Y) ≤ regularDistance X + regularDistance Y := by
  classical
  rw [← regularDistance_copies (Equiv.Set.sumCompl S).surjective,copies_cutSum]
  exact regularDistance_directSum_le X Y

@[simp] theorem regularDistance_parallelExtension (U : Submodule (ZMod 2) (ι → ZMod 2))
    (i : ι) : regularDistance (parallelExtension U i) = regularDistance U :=
  regularDistance_copies (π := Sum.elim id (fun _ : Unit ↦ i)) (fun j ↦ ⟨.inl j,rfl⟩) U

end GroupOptimization.GeneralDeltaIP.Binary

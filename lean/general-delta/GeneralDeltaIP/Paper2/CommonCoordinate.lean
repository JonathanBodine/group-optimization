import GeneralDeltaIP.Paper2.CommonRank

/-! # The rank of the quotient for a coordinate projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)}
variable {p : ℕ} [Fact p.Prime]

theorem mod_vanishing (X : Set ι) :
    modP p (vanishing X) = LinearMap.ker (restrictCoords (ZMod p) X) := by
  classical
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := LinearMap.mem_ker.mp (mem_integralPoints.mp hz :
      (fun i ↦ (z i : ℚ)) ∈ LinearMap.ker (restrictCoords ℚ X))
    ext i
    have eq : z i = 0 := Int.cast_injective (α := ℚ) ((congrFun h i).trans Int.cast_zero.symm)
    change (z i : ZMod p) = 0
    simp [eq]
  · intro h
    let z := fun i ↦ if i ∈ X then (0:ℤ) else ((v i).val : ℤ)
    refine ⟨z,mem_integralPoints.mpr (LinearMap.mem_ker.mpr ?_),?_⟩
    · ext i
      change (z i : ℚ) = 0
      simp [z]
    · ext i
      by_cases hi : i ∈ X
      · have he : v i = 0 := congrFun h ⟨i,hi⟩
        simp [z,hi,he]
      · simp [z,hi]

theorem projection_loss [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι) [Fintype X] :
    finrank ℚ (project L X) - finrank (ZMod p) (project (modP p L) X) =
    rank L (vanishing X) p := by
  have c := (codimensions L (vanishing X) p).2.2.1
  rw [mod_vanishing,finrank_modP] at c
  have a := finrank_map_add_finrank_inf_ker L (restrictCoords ℚ X)
  have b := finrank_map_add_finrank_inf_ker (modP p L) (restrictCoords (ZMod p) X)
  rw [finrank_modP] at b
  unfold project
  unfold vanishing at *
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common

import GeneralDeltaChallenges.Restore
import GeneralDeltaIP.SparseRepair.Basic

/-! # The two comparison deficits under expansion

Working with the two directed quantities separately lets us pay for
enforcing the short equations only once, before the first reverse step.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Replication

section Linear

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  (U V W : Submodule K E)

theorem deficit_inf_le : deficit (U ⊓ W) (V ⊓ W) ≤ deficit U V := by
  have h : (U ⊓ W) ⊓ (V ⊓ W) = (U ⊓ W) ⊓ V := by
    exact le_antisymm (inf_le_inf_left _ inf_le_left)
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  have := deficit_mono (inf_le_left : U ⊓ W ≤ U) V
  unfold deficit at *
  rwa [h]

variable [AddCommGroup F] [Module K F]

theorem deficit_map_le (f : E →ₗ[K] F) :
    deficit (U.map f) (V.map f) ≤ deficit U V := by
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker (U ⊓ V) f
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f)
    (inf_le_left : U ⊓ V ≤ U))
  have := Submodule.finrank_mono (show (U ⊓ V).map f ≤ U.map f ⊓ V.map f from
    le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  unfold deficit
  omega

end Linear

variable {ι κ μ : Type} [Finite ι] [Finite κ] {K : Type} [Field K]

theorem deficit_directSum (P : Submodule K (ι → K)) (U V : Submodule K (κ → K)) :
    deficit (directSum P U) (directSum P V) = deficit U V := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hi : directSum P U ⊓ directSum P V = directSum P (U ⊓ V) := by
    ext x
    simp only [Submodule.mem_inf, mem_directSum]
    tauto
  rw [deficit, hi, finrank_directSum, finrank_directSum, deficit]
  omega

theorem deficit_matching_le (P : Submodule (ZMod 2) (ι → ZMod 2))
    (U V : Submodule (ZMod 2) (κ → ZMod 2)) (a : μ → ι) (b : μ → κ) :
    deficit (matching P U a b) (matching P V a b) ≤ deficit U V :=
  (deficit_inf_le (directSum P U) (directSum P V) _).trans_eq (deficit_directSum P U V)

end GroupOptimization.GeneralDeltaIP.Binary

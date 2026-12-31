import GeneralDeltaChallenges.Binary

/-!
# Distance and linear images

We use intersection dimensions to prove the triangle inequality and
nonexpansion under linear images. These apply to the distance of facts
a590f58fcafc01a3 and 307009b1bfcc0899(2c).
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E]
variable (U V W : Submodule K E)

@[simp] theorem distance_self : distance U U = 0 := by
  rw [distance, inf_idem, max_self, Nat.sub_self]

theorem distance_comm : distance U V = distance V U := by
  rw [distance, distance, max_comm, inf_comm]

variable [FiniteDimensional K E]

theorem distance_eq_zero_iff : distance U V = 0 ↔ U = V := by
  refine ⟨fun h => ?_, fun h => h ▸ distance_self V⟩
  have hle := max_le_iff.mp (Nat.sub_eq_zero_iff_le.mp h)
  have hU := Submodule.eq_of_le_of_finrank_le inf_le_left hle.1
  have hV := Submodule.eq_of_le_of_finrank_le inf_le_right hle.2
  exact hU.symm.trans hV

theorem distance_of_le {U V : Submodule K E} (h : U ≤ V) :
    distance U V = finrank K V - finrank K U := by
  rw [distance, inf_eq_left.mpr h, max_eq_right (Submodule.finrank_mono h)]

omit [FiniteDimensional K E] in
theorem distance_le_iff {r : ℕ} :
    distance U V ≤ r ↔
      finrank K U ≤ finrank K ↥(U ⊓ V) + r ∧
      finrank K V ≤ finrank K ↥(U ⊓ V) + r := by
  rw [distance, Nat.sub_le_iff_le_add, add_comm r, max_le_iff]

theorem distance_triangle : distance U W ≤ distance U V + distance V W := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (V ⊓ W)
  have h₂ := Submodule.finrank_mono
    (show (U ⊓ V) ⊔ (V ⊓ W) ≤ V from sup_le inf_le_right inf_le_left)
  have h₃ := Submodule.finrank_mono
    (show (U ⊓ V) ⊓ (V ⊓ W) ≤ U ⊓ W from inf_le_inf inf_le_left inf_le_right)
  unfold distance
  omega

/-- Pinning by a fixed subspace cannot increase distance. -/
theorem distance_inf_le : distance (U ⊓ W) (V ⊓ W) ≤ distance U V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) (U ⊓ V)
  have := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ W) (U ⊓ V)
  have := Submodule.finrank_mono
    (show (U ⊓ W) ⊔ (U ⊓ V) ≤ U from sup_le inf_le_left inf_le_left)
  have := Submodule.finrank_mono
    (show (V ⊓ W) ⊔ (U ⊓ V) ≤ V from sup_le inf_le_left inf_le_right)
  have := Submodule.finrank_mono (show (U ⊓ W) ⊓ (U ⊓ V) ≤ (U ⊓ W) ⊓ (V ⊓ W) from
    le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)))
  have := Submodule.finrank_mono (show (V ⊓ W) ⊓ (U ⊓ V) ≤ (U ⊓ W) ⊓ (V ⊓ W) from
    le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)) inf_le_left)
  unfold distance
  omega

theorem finrank_le_finrank_add_distance : finrank K U ≤ finrank K V + distance U V := by
  have := Submodule.finrank_mono (inf_le_right : U ⊓ V ≤ V)
  unfold distance
  omega

variable [AddCommGroup F] [Module K F]

/-- Rank–nullity for a map on a subspace, with the kernel in the original ambient space. -/
theorem finrank_map_add_finrank_inf_ker (f : E →ₗ[K] F) :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype] at h
  exact h

/-- A common linear map cannot increase distance, even if it has a kernel. -/
theorem distance_map_le [FiniteDimensional K F] (f : E →ₗ[K] F) :
    distance (U.map f) (V.map f) ≤ distance U V := by
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker V f
  have := finrank_map_add_finrank_inf_ker (U ⊓ V) f
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker f from inf_le_inf inf_le_left le_rfl)
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊓ LinearMap.ker f ≤ V ⊓ LinearMap.ker f from inf_le_inf inf_le_right le_rfl)
  have := Submodule.finrank_mono (show (U ⊓ V).map f ≤ U.map f ⊓ V.map f from
    le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  unfold distance
  omega

variable [FiniteDimensional K F] (P : Submodule K F)

private theorem finrank_submodule_prod :
    finrank K (U.prod P) = finrank K U + finrank K P := by
  rw [(U.prodEquiv P).finrank_eq, Module.finrank_prod]

/-- A common factor on the right contributes the same dimension to both
spaces and their intersection. -/
@[simp] theorem distance_prod_right : distance (U.prod P) (V.prod P) = distance U V := by
  rw [distance, distance, Submodule.prod_inf_prod, inf_idem,
    finrank_submodule_prod, finrank_submodule_prod, finrank_submodule_prod]
  omega

@[simp] theorem distance_prod_left : distance (P.prod U) (P.prod V) = distance U V := by
  rw [distance, distance, Submodule.prod_inf_prod, inf_idem,
    finrank_submodule_prod, finrank_submodule_prod, finrank_submodule_prod]
  omega

end GroupOptimization.GeneralDeltaIP.Binary

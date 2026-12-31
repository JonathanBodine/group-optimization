import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Binary.Metric

/-!
# Coordinate projections and sections

A pinned word is determined by its surviving coordinates. Rank–nullity
on the opposite shore computes the section dimension, and extending by
zero identifies sections with duals of projections (fact a590f58fcafc01a3).
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K]
variable {U V : Submodule K (ι → K)} {S : Set ι}

@[simp] theorem restrictCoords_apply (S : Set ι) (x : ι → K) (i : S) :
    restrictCoords K S x i = x i := rfl

theorem mem_project {x : S → K} :
    x ∈ project U S ↔ ∃ y ∈ U, restrictCoords K S y = x := Iff.rfl

theorem mem_sectionSpace {x : S → K} :
    x ∈ sectionSpace U S ↔
      ∃ y ∈ U, restrictCoords K Sᶜ y = 0 ∧ restrictCoords K S y = x := by
  rw [sectionSpace, mem_project]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

theorem project_mono (h : U ≤ V) (S : Set ι) : project U S ≤ project V S :=
  Submodule.map_mono h

theorem sectionSpace_mono (h : U ≤ V) (S : Set ι) : sectionSpace U S ≤ sectionSpace V S :=
  project_mono (inf_le_inf h le_rfl) S

theorem sectionSpace_le_project (U : Submodule K (ι → K)) (S : Set ι) :
    sectionSpace U S ≤ project U S := project_mono inf_le_left S

/-- Every word on a shore admits an extension vanishing on the other shore. -/
theorem exists_zero_extension (S : Set ι) (x : S → K) :
    ∃ y : ι → K, restrictCoords K Sᶜ y = 0 ∧ restrictCoords K S y = x := by
  classical
  refine ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, ?_, ?_⟩
  · funext i
    exact dite_eq_right (show (i : ι) ∉ S from i.property)
  · funext i
    exact dite_eq_left i.property

variable [Fintype ι]
variable (U V S)

/-- Restriction loses no additional dimension once the other shore is pinned. -/
theorem finrank_sectionSpace_eq_finrank_inf_ker :
    finrank K (sectionSpace U S) = finrank K ↥(U ⊓ LinearMap.ker (restrictCoords K Sᶜ)) := by
  have h : (U ⊓ LinearMap.ker (restrictCoords K Sᶜ)) ⊓
      LinearMap.ker (restrictCoords K S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hc := LinearMap.mem_ker.mp hx.1.2
    have hs := LinearMap.mem_ker.mp hx.2
    change x = 0
    funext i
    by_cases hi : i ∈ S
    · exact congrFun hs ⟨i, hi⟩
    · exact congrFun hc ⟨i, hi⟩
  have hr := finrank_map_add_finrank_inf_ker
    (U ⊓ LinearMap.ker (restrictCoords K Sᶜ)) (restrictCoords K S)
  rw [h, finrank_bot, add_zero] at hr
  exact hr

theorem finrank_sectionSpace_add_finrank_project :
    finrank K (sectionSpace U S) + finrank K (project U Sᶜ) = finrank K U := by
  rw [finrank_sectionSpace_eq_finrank_inf_ker, add_comm]
  exact finrank_map_add_finrank_inf_ker U (restrictCoords K Sᶜ)

theorem finrank_sectionSpace :
    finrank K (sectionSpace U S) = finrank K U - finrank K (project U Sᶜ) := by
  have := finrank_sectionSpace_add_finrank_project U S
  omega

theorem finrank_project_le : finrank K (project U S) ≤ finrank K U :=
  Submodule.finrank_map_le _ _

theorem distance_project_le : distance (project U S) (project V S) ≤ distance U V := by
  classical
  exact distance_map_le U V (restrictCoords K S)

/-- Only the surviving coordinates contribute to pairing with a pinned word. -/
theorem dotProduct_restrictCoords [Fintype S] (x y : ι → K)
    (hy : restrictCoords K Sᶜ y = 0) :
    x ⬝ᵥ y = restrictCoords K S x ⬝ᵥ restrictCoords K S y := by
  unfold dotProduct
  change (∑ i, x i * y i) = ∑ i : S, x i * y i
  rw [Finset.sum_set_coe (f := fun i => x i * y i)]
  apply (Finset.sum_subset (Finset.subset_univ S.toFinset) _).symm
  intro i _ hi
  have h : y i = 0 := congrFun hy ⟨i, fun h => hi (Set.mem_toFinset.mpr h)⟩
  exact mul_eq_zero_of_right _ h

theorem dual_project [Fintype S] : dual (project U S) = sectionSpace (dual U) S := by
  ext x
  rw [mem_dual, mem_sectionSpace]
  constructor
  · intro hx
    obtain ⟨y, hc, hs⟩ := exists_zero_extension S x
    refine ⟨y, mem_dual.mpr ?_, hc, hs⟩
    intro z hz
    rw [dotProduct_restrictCoords S z y hc, hs]
    exact hx _ (mem_project.mpr ⟨z, hz, rfl⟩)
  · rintro ⟨y, hy, hc, rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ := mem_project.mp hz
    rw [← dotProduct_restrictCoords S w y hc]
    exact mem_dual.mp hy _ hw

theorem dual_sectionSpace [Fintype S] : dual (sectionSpace U S) = project (dual U) S := by
  simpa using (congrArg dual (dual_project (dual U) S)).symm

theorem distance_sectionSpace_le :
    distance (sectionSpace U S) (sectionSpace V S) ≤ distance U V := by
  classical
  rw [← distance_dual, dual_sectionSpace, dual_sectionSpace, ← distance_dual U V]
  exact distance_project_le (dual U) (dual V) S

end GroupOptimization.GeneralDeltaIP.Binary

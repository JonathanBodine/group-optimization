import GroupOptimization.Verifier.Parity
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate spaces for binary distance and cut order

The binary case takes `K = ZMod 2`. Keeping the field implicit also lets us
state compatibility with rational perpendiculars and coordinate minors.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι : Type} [Field K]

/-- The larger of the two codimensions of the intersection. We allow any
ambient vector space to also cover Cartesian products of coordinate spaces. -/
noncomputable def distance {E : Type} [AddCommGroup E] [Module K E]
    (U V : Submodule K E) : ℕ :=
  max (finrank K U) (finrank K V) - finrank K ↥(U ⊓ V)

/-- The annihilator for the ordinary dot product, also in characteristic two. -/
noncomputable def dual [Fintype ι] (U : Submodule K (ι → K)) : Submodule K (ι → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) U

/-- Restrict a word to the surviving coordinates. -/
def restrictCoords (K : Type) [Field K] (S : Set ι) : (ι → K) →ₗ[K] (S → K) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection forgets all coordinates off `S`. -/
def project (U : Submodule K (ι → K)) (S : Set ι) : Submodule K (S → K) :=
  U.map (restrictCoords K S)

/-- Section first pins every coordinate off `S` to zero, then forgets them. -/
def sectionSpace (U : Submodule K (ι → K)) (S : Set ι) : Submodule K (S → K) :=
  project (U ⊓ LinearMap.ker (restrictCoords K Sᶜ)) S

/-- The cut order counts the dimensions shared by the two shores. -/
noncomputable def cutOrder (U : Submodule K (ι → K)) (S : Set ι) : ℕ :=
  finrank K (project U S) + finrank K (project U Sᶜ) - finrank K U

end GroupOptimization.DeltaModularIP.Shared.Binary

/-!
# Distance and linear images

We use intersection dimensions to prove the triangle inequality and
nonexpansion under linear images.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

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

end GroupOptimization.DeltaModularIP.Shared.Binary

/-!
# Perpendiculars and distance

The dot product is nondegenerate even when a nonzero word can be orthogonal
to itself.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι : Type} [Field K] [Fintype ι]

theorem mem_dual {x : ι → K} {U : Submodule K (ι → K)} :
    x ∈ dual U ↔ ∀ y ∈ U, y ⬝ᵥ x = 0 := Iff.rfl

private theorem dot_nondegenerate :
    (dotProductBilin K K : LinearMap.BilinForm K (ι → K)).Nondegenerate := by
  constructor
  · exact fun x hx => dotProduct_eq_zero x hx
  · intro x hx
    exact dotProduct_eq_zero x fun y => (dotProduct_comm x y).trans (hx y)

variable (U V : Submodule K (ι → K))

theorem finrank_dual : finrank K (dual U) = Fintype.card ι - finrank K U := by
  rw [dual, LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate, finrank_pi]

theorem finrank_add_finrank_dual : finrank K U + finrank K (dual U) = Fintype.card ι := by
  have h := U.finrank_le
  rw [finrank_pi] at h
  rw [finrank_dual, Nat.add_sub_of_le h]

@[simp] theorem dual_dual : dual (dual U) = U := by
  apply LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate
  exact fun x y h => (dotProduct_comm y x).trans h

theorem dual_antitone : Antitone (dual (K := K) (ι := ι)) := by
  intro U V h x hx
  exact mem_dual.mpr fun y hy => mem_dual.mp hx _ (h hy)

theorem dual_le_dual_iff : dual U ≤ dual V ↔ V ≤ U := by
  refine ⟨fun h => ?_, fun h => dual_antitone h⟩
  simpa using dual_antitone h

theorem dual_sup : dual (U ⊔ V) = dual U ⊓ dual V := by
  apply le_antisymm (le_inf (dual_antitone le_sup_left) (dual_antitone le_sup_right))
  rw [← dual_le_dual_iff, dual_dual]
  apply sup_le
  · simpa using dual_antitone (inf_le_left : dual U ⊓ dual V ≤ dual U)
  · simpa using dual_antitone (inf_le_right : dual U ⊓ dual V ≤ dual V)

theorem dual_inf : dual (U ⊓ V) = dual U ⊔ dual V := by
  simpa using (congrArg dual (dual_sup (dual U) (dual V))).symm

/-- A subtraction-free form of the dual intersection dimension formula. -/
theorem finrank_dual_inf_dual :
    finrank K ↥(dual U ⊓ dual V) + finrank K U + finrank K V =
      Fintype.card ι + finrank K ↥(U ⊓ V) := by
  rw [← dual_sup]
  have := finrank_add_finrank_dual (U ⊔ V)
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

@[simp] theorem distance_dual : distance (dual U) (dual V) = distance U V := by
  have := finrank_add_finrank_dual U
  have := finrank_add_finrank_dual V
  have := finrank_dual_inf_dual U V
  unfold distance
  omega

end GroupOptimization.DeltaModularIP.Shared.Binary

/-!
# Coordinate projections and sections

A pinned word is determined by its surviving coordinates. Rank–nullity
on the opposite shore computes the section dimension, and extending by
zero identifies sections with duals of projections.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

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

end GroupOptimization.DeltaModularIP.Shared.Binary

/-!
# Cut order via a single shore

The cut order is the codimension of the supported section in the
projection. Duality exchanges these two spaces and reverses the inclusion.
This proves the cut identities.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι : Type} [Field K] (U V : Submodule K (ι → K)) (S : Set ι)

@[simp] theorem cutOrder_compl : cutOrder U Sᶜ = cutOrder U S := by
  rw [cutOrder, cutOrder, compl_compl, add_comm]

variable [Fintype ι]

theorem cutOrder_add_finrank_sectionSpace :
    cutOrder U S + finrank K (sectionSpace U S) = finrank K (project U S) := by
  have := finrank_sectionSpace_add_finrank_project U S
  have := Submodule.finrank_mono (sectionSpace_le_project U S)
  unfold cutOrder
  omega

theorem cutOrder_add_finrank :
    cutOrder U S + finrank K U = finrank K (project U S) + finrank K (project U Sᶜ) := by
  rw [← finrank_sectionSpace_add_finrank_project U S, ← add_assoc,
    cutOrder_add_finrank_sectionSpace]

theorem cutOrder_eq_distance : cutOrder U S = distance (sectionSpace U S) (project U S) := by
  classical
  rw [distance_of_le (sectionSpace_le_project U S),
    ← cutOrder_add_finrank_sectionSpace U S, Nat.add_sub_cancel]

theorem cutOrder_eq_zero_iff : cutOrder U S = 0 ↔ sectionSpace U S = project U S := by
  classical
  rw [cutOrder_eq_distance, distance_eq_zero_iff]

theorem cutOrder_le_finrank_project : cutOrder U S ≤ finrank K (project U S) :=
  (cutOrder_add_finrank_sectionSpace U S).symm ▸ Nat.le_add_right _ _

theorem cutOrder_le_finrank : cutOrder U S ≤ finrank K U :=
  (cutOrder_le_finrank_project U S).trans (finrank_project_le U S)

/-- Dimension of a dual projection. Using addition avoids truncated subtraction
when the original rank exceeds the number of surviving coordinates. -/
theorem finrank_project_dual_add_finrank [Fintype S] :
    finrank K (project (dual U) S) + finrank K U =
      Fintype.card S + finrank K (project U Sᶜ) := by
  rw [← dual_sectionSpace, ← finrank_sectionSpace_add_finrank_project U S, ← add_assoc,
    add_comm (finrank K (dual _)), finrank_add_finrank_dual]

@[simp] theorem cutOrder_dual : cutOrder (dual U) S = cutOrder U S := by
  classical
  rw [cutOrder_eq_distance, cutOrder_eq_distance, ← dual_project, ← dual_sectionSpace,
    distance_dual, distance_comm]

theorem cutOrder_le_finrank_dual : cutOrder U S ≤ finrank K (dual U) := by
  rw [← cutOrder_dual U]
  exact cutOrder_le_finrank (dual U) S

theorem cutOrder_le_card [Fintype S] : cutOrder U S ≤ Fintype.card S := by
  apply (cutOrder_le_finrank_project U S).trans
  simpa only [finrank_pi] using (project U S).finrank_le

/-- Changing the space by distance `r` increases each cut order by at most `2r`.
Swap the two spaces for the reverse inequality. -/
theorem cutOrder_le_add_two_mul_distance :
    cutOrder U S ≤ cutOrder V S + 2 * distance U V := by
  classical
  rw [cutOrder_eq_distance, cutOrder_eq_distance]
  have := distance_triangle (sectionSpace U S) (sectionSpace V S) (project U S)
  have := distance_triangle (sectionSpace V S) (project V S) (project U S)
  have := distance_sectionSpace_le U V S
  have hp := distance_project_le V U S
  rw [distance_comm V U] at hp
  omega

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Restriction of a single cut to surviving labels

The original projected words map onto the new projection, and supported
words map into the new section. Hence the dimension gap cannot grow.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K))
variable (S X : Set ι) [Fintype S]

theorem cutOrder_project_le :
    cutOrder (project U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X := by
  classical
  let T : Set S := Subtype.val ⁻¹' X
  let f : (X → K) →ₗ[K] (T → K) :=
    { toFun := fun x i ↦ x ⟨i.val.val,i.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp : (project U X).map f = project (project U S) T := by
    rw [project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have hs : (sectionSpace U X).map f ≤ sectionSpace (project U S) T := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hz,rfl⟩ := mem_sectionSpace.mp hx
    refine mem_sectionSpace.mpr ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,?_,rfl⟩
    funext i
    exact congrFun hz ⟨i.val.val,i.property⟩
  have h := distance_map_le (sectionSpace U X) (project U X) f
  rw [hp,distance_of_le (hs.trans (sectionSpace_le_project _ _))] at h
  rw [cutOrder_eq_distance,cutOrder_eq_distance,distance_of_le (sectionSpace_le_project _ _)]
  exact (Nat.sub_le_sub_left (Submodule.finrank_mono hs) _).trans h

theorem cutOrder_section_le :
    cutOrder (sectionSpace U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X := by
  rw [← cutOrder_dual,dual_sectionSpace,← cutOrder_dual U X]
  exact cutOrder_project_le (dual U) S X

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Row signings on arbitrary finite index types

This is Paper II's parity form of Ghouila–Houri, reindexed so that the
rows of a block matrix can be split into the two summands.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary.Glue

open Matrix Polyhedra Verifier

variable {I J : Type} [Fintype I]

/-- A signed sum of entries in column `j`. -/
def activity (A : Matrix I J ℤ) (u : I → ℤ) (j : J) : ℤ :=
  ∑ i, A i j * u i

theorem tu_iff_rows [Fintype J] (A : Matrix I J ℤ) :
    A.IsTotallyUnimodular ↔ ∀ x : I → ℤ, ∃ u : I → ℤ,
      (∀ i, Matches (u i) (x i)) ∧ ∀ j, Ternary (activity A u j) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let M := A.transpose.submatrix f.symm e.symm
  have hm : A.IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
    refine ⟨fun h ↦ h.transpose.submatrix _ _,fun h ↦ ?_⟩
    convert (h.submatrix f e).transpose using 1
    ext i j
    simp [M]
  refine hm.trans ((tu_iff_signing (A := M)).trans ?_)
  constructor
  · intro h x
    obtain ⟨u,hu,ha⟩ := h (x ∘ e.symm)
    refine ⟨u ∘ e,fun i ↦ by simpa using hu (e i),fun j ↦ ?_⟩
    have hj := ha (f j)
    rw [mulVec,dotProduct,← e.sum_comp] at hj
    simpa [M,activity] using hj
  · intro h x
    obtain ⟨u,hu,ha⟩ := h (x ∘ e)
    refine ⟨u ∘ e.symm,fun i ↦ by simpa using hu (e.symm i),fun j ↦ ?_⟩
    rw [mulVec,dotProduct,← e.sum_comp]
    simpa [M,activity] using ha (f.symm j)

/-- A pair of signed columns for which the sum of the two activities is
also ternary under every balanced row signing. -/
structure Compatible (A : Matrix I J ℤ) (a : Fin 2 → J) (e : Fin 2 → ℤ) : Prop where
  unit : ∀ k, e k = 1 ∨ e k = -1
  bound : ∀ u : I → ℤ, (∀ j, Ternary (activity A u j)) →
    Ternary (activity A u (a 0) * e 0 + activity A u (a 1) * e 1)

theorem ternary_scale {x s : ℤ} (hx : Ternary x) (hs : s = 1 ∨ s = -1) :
    Ternary (x * s) := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> unfold Ternary <;> decide

theorem matches_scale {x y s : ℤ} (h : Matches x y) (hs : s = 1 ∨ s = -1) :
    Matches (x * s) y := by
  refine ⟨ternary_scale h.1 hs,?_⟩
  rw [← h.2]
  rcases hs with rfl | rfl <;> rcases h.1 with h | h | h <;> rw [h] <;> decide

private theorem ternary_bounds (x : ℤ) : Ternary x ↔ -1 ≤ x ∧ x ≤ 1 := by
  unfold Ternary
  omega

/-- Each pair lies in the integer hexagon `|x|,|y|,|x+y| ≤ 1`. One choice
of relative sign keeps both combined coordinates ternary. -/
theorem align {x y : Fin 2 → ℤ} (hx : ∀ i, Ternary (x i)) (hy : ∀ i, Ternary (y i))
    (hs : Ternary (x 0 + x 1)) (ht : Ternary (y 0 + y 1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, Ternary (x i + y i * s) := by
  by_cases h : ∀ i, Ternary (x i + y i)
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨-1,Or.inr rfl,fun i ↦ ?_⟩
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hy₀ := hy 0
  have hy₁ := hy 1
  simp only [Fin.forall_fin_two,ternary_bounds] at h hs ht hx₀ hx₁ hy₀ hy₁
  rw [ternary_bounds,mul_neg_one]
  fin_cases i <;> simp <;> omega

end GroupOptimization.DeltaModularIP.Shared.Binary.Glue

/-! # Appending two checks to a block diagonal matrix

The checks compare the two pairs of markers modulo two. Over the integers
each pair comes with its own signs. We may negate all selected rows on the
right to keep both check columns balanced.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary.Glue

open Matrix Polyhedra Verifier

variable {I J ι κ : Type} {A : Matrix I ι ℤ} {B : Matrix J κ ℤ}
variable {a : Fin 2 → ι} {b : Fin 2 → κ} {e f : Fin 2 → ℤ}

def checkedMatrix (A : Matrix I ι ℤ) (B : Matrix J κ ℤ)
    (a : Fin 2 → ι) (b : Fin 2 → κ) (e f : Fin 2 → ℤ) :
    Matrix (I ⊕ J) ((ι ⊕ κ) ⊕ Fin 2) ℤ :=
  fromCols (fromBlocks A 0 0 B) (fromRows (fun i k ↦ A i (a k) * e k)
    (fun j k ↦ B j (b k) * f k))

variable [Fintype I] [Fintype J]

private theorem activity_check (u : I → ℤ) (v : J → ℤ) (s : ℤ) (k : Fin 2) :
    activity (checkedMatrix A B a b e f) (Sum.elim u (fun j ↦ v j * s)) (.inr k) =
      activity A u (a k) * e k + activity B v (b k) * f k * s := by
  simp only [activity,checkedMatrix,Fintype.sum_sum_type,fromCols_apply_inr,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · change A i (a k) * e k * u i = _
    ring
  · change B i (b k) * f k * (v i * s) = _
    ring

theorem checkedMatrix_tu [Fintype ι] [Fintype κ]
    (hA : A.IsTotallyUnimodular) (hB : B.IsTotallyUnimodular)
    (ha : Compatible A a e) (hb : Compatible B b f) :
    (checkedMatrix A B a b e f).IsTotallyUnimodular := by
  apply (tu_iff_rows _).mpr
  intro x
  obtain ⟨u,hu,hU⟩ := (tu_iff_rows _).mp hA (x ∘ Sum.inl)
  obtain ⟨v,hv,hV⟩ := (tu_iff_rows _).mp hB (x ∘ Sum.inr)
  obtain ⟨s,hs,hpair⟩ := align (x := fun k ↦ activity A u (a k) * e k)
    (y := fun k ↦ activity B v (b k) * f k)
    (fun k ↦ ternary_scale (hU _) (ha.unit k)) (fun k ↦ ternary_scale (hV _) (hb.unit k))
    (ha.bound u hU) (hb.bound v hV)
  refine ⟨Sum.elim u (fun j ↦ v j * s),?_,?_⟩
  · rintro (i | j)
    · exact hu i
    · exact matches_scale (hv j) hs
  · rintro ((i | j) | k)
    · simpa [activity,checkedMatrix,Fintype.sum_sum_type] using hU i
    · simpa [activity,checkedMatrix,Fintype.sum_sum_type,Finset.sum_mul,mul_assoc] using
        ternary_scale (hV j) hs
    · rw [activity_check]
      exact hpair k

end GroupOptimization.DeltaModularIP.Shared.Binary.Glue

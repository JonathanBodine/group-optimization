import TrimodularIP.Toolkit.Minor

/-! # The ordinary definition of a coordinate basis and circuit columns -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

def restrictLinear (V : Submodule ℝ (ι → ℝ)) (B : Set ι) : V →ₗ[ℝ] (B → ℝ) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem basis_of_tests (hv : UnitSpace V) (hs : Separates V B)
    (ht : ∀ i ∈ B, ∃ x ∈ V, x i ≠ 0 ∧ ∀ j ∈ B, j ≠ i → x j = 0) : CoordBasis V B := by
  obtain ⟨U,hu,H⟩ := chooseBasis hv hs
  have he : U = B := by
    refine Set.Subset.antisymm hu (fun i hi ↦ ?_)
    obtain ⟨x,hx,hne,hz⟩ := ht i hi
    by_contra hn
    exact hne (congrFun (H.sep _ hx (fun j hj ↦ hz _ (hu hj)
      (fun h ↦ hn (h ▸ hj)))) i)
  rwa [← he]

theorem coord_iff (hv : UnitSpace V) :
    CoordBasis V B ↔ Bijective (restrictLinear V B) := by
  constructor
  · intro H
    exact ⟨fun x y he ↦ Subtype.ext (H.sep.ext x.property y.property
      (fun i hi ↦ congrFun he ⟨i,hi⟩)),
      fun u ↦ ⟨⟨_,coord_mem H u⟩,funext (at_coord H u)⟩⟩
  intro hh
  apply basis_of_tests hv
  · intro z hz he
    have : (⟨z,hz⟩ : V) = 0 := hh.1 (funext fun i ↦ he _ i.property)
    exact congrArg Subtype.val this
  intro i hi
  let a : B := ⟨i,hi⟩
  obtain ⟨x,hx⟩ := hh.2 (Pi.single a 1)
  refine ⟨x.val,x.property,?_,fun j hj hji ↦ ?_⟩
  · change restrictLinear V B x a ≠ 0
    simp [hx]
  · change restrictLinear V B x ⟨j,hj⟩ = 0
    rw [hx,Pi.single_eq_of_ne (fun e ↦ hji (congrArg Subtype.val e))]

theorem any_basis (hv : UnitSpace V) (h : Bijective (restrictLinear V B)) :
    ∃ D : Matrix ι B ℤ, D.IsTotallyUnimodular ∧ columns D = V ∧
    D.submatrix (Subtype.val : B → ι) id = 1 ∧ (∀ j, Circuit V (D.col j)) ∧
    ∀ x ∈ V, realMat D *ᵥ (fun i ↦ x i.val) = x := by
  have H := (coord_iff hv).mpr h
  refine ⟨coord H,coord_tu H hv,coord_range H,?_,fun j ↦ (coord_spec H j).1,
    fun _ ↦ rebuild H⟩
  ext i j
  rw [Matrix.one_apply]
  exact identity H i j

theorem circuit_column (hv : UnitSpace V) (hq : Circuit V q) :
    ∃ (B : Set ι) (H : CoordBasis V B) (j : B), q = (coord H).col j ∨ q = -(coord H).col j := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hq.elementary.ne
  have ha' : q a ≠ 0 := by simpa using ha
  obtain ⟨U,hU,hz,H⟩ := adaptedBasis hv hq ha'
  let j : (insert a U : Set ι) := ⟨a,by simp⟩
  refine ⟨_,H,j,?_⟩
  have he : realVec q = (q a : ℝ) • realVec ((coord H).col j) := by
    apply H.sep.ext hq.elementary.mem (V.smul_mem _ (coord_spec H j).1.elementary.mem)
    intro i hi
    by_cases h : i = a
    · subst i
      simp [show coord H a j = 1 from (coord_spec H j).2.1]
    · simp [hz _ ((Set.mem_insert_iff.mp hi).resolve_left h),(coord_spec H j).2.2 i hi h]
  have hb := abs_le.mp (hv.unit q hq a)
  rcases (show q a = 1 ∨ q a = -1 by omega) with h|h
  · left
    exact realVec_injective (by simpa [h] using he)
  · right
    apply realVec_injective
    rw [show realVec (-((coord H).col j)) = -realVec ((coord H).col j) by ext; simp]
    simpa [h] using he

end GroupOptimization.TrimodularIP.Toolkit

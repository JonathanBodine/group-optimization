import TrimodularIP.Toolkit.Basis

/-! # Column bases and coordinate bases of their kernels, Lemma 2.1(e) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

variable {T : Matrix κ ι ℤ}

def onSet (S : Set ι) (u : S → ℝ) : ι → ℝ :=
  fun i ↦ if hi : i ∈ S then u ⟨i,hi⟩ else 0

theorem apply_onSet (M : Matrix κ ι ℝ) (u : S → ℝ) :
    M *ᵥ onSet S u = (M.submatrix id Subtype.val) *ᵥ u := by
  ext j
  rw [mulVec,dotProduct,← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S)]
  rw [show (∑ i : {i // i ∉ S}, M j i.val * onSet S u i.val) = 0 from
    sum_eq_zero fun i _ ↦ by simp [onSet,i.property],add_zero]
  exact sum_congr rfl (fun i _ ↦ by simp [onSet,i.property])

/-- The chosen columns are linearly independent and span the entire column space. -/
structure ColumnBasis (T : Matrix κ ι ℤ) (S : Set ι) : Prop where
  independent : LinearIndependent ℝ ((realMat T).col ∘ (Subtype.val : S → ι))
  span : columns (T.submatrix id (Subtype.val : S → ι)) = columns T

theorem complement [Fintype κ] (ht : T.IsTotallyUnimodular) (H : ColumnBasis T S) :
    CoordBasis (null T) Sᶜ := by
  let M := (realMat T).submatrix id (Subtype.val : S → ι)
  have hinj : Injective M.mulVec := mulVec_injective_iff.mpr H.independent
  apply basis_of_tests (UnitSpace.of_null ht)
  · intro z hz he
    let u := fun i : S ↦ z i.val
    have eq : onSet S u = z := by
      ext i
      by_cases h : i ∈ S
      · simp [onSet,u,h]
      · simp [onSet,h,he i h]
    have hu : u = 0 := by
      apply hinj
      rw [mulVec_zero]
      change ((realMat T).submatrix id Subtype.val) *ᵥ u = 0
      rw [← apply_onSet,eq]
      exact hz
    rw [← eq,hu]
    ext i; simp [onSet]
  intro i hi
  have hi' : i ∉ S := hi
  have hmem : (realMat T).col i ∈ columns T := ⟨Pi.single i 1,mulVec_single_one _ _⟩
  rw [← H.span] at hmem
  obtain ⟨u,hu⟩ := hmem
  refine ⟨Pi.single i 1 - onSet S u,?_,by simp [onSet,hi'],?_⟩
  · change realMat T *ᵥ _ = 0
    rw [mulVec_sub,mulVec_single_one,apply_onSet]
    exact sub_eq_zero.mpr hu.symm
  · intro j hj hji
    simp [onSet,show j ∉ S from hj,Pi.single_eq_of_ne hji]

end GroupOptimization.TrimodularIP.Toolkit

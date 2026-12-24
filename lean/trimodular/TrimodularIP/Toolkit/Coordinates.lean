import TrimodularIP.Representatives.Coordinates
import TrimodularIP.Sites.Orthogonal

/-! # Coordinate parametrizations for TU kernels, Lemma 2.1(a) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

variable (H : CoordBasis V B)

/-- Inverse columns indexed by the chosen positions. -/
def coord (H : CoordBasis V B) : Matrix ι B ℤ :=
  Matrix.of fun i j ↦ (H.col j.val j.property).choose i

theorem coord_spec (j : B) :
    Circuit V ((coord H).col j) ∧ coord H j.val j = 1 ∧
    ∀ i ∈ B, i ≠ j.val → coord H i j = 0 :=
  (H.col j.val j.property).choose_spec

theorem identity (a b : B) : coord H a.val b = if a = b then 1 else 0 := by
  split
  · subst a; exact (coord_spec H b).2.1
  · exact (coord_spec H b).2.2 a.val a.property (Subtype.val_injective.ne ‹a ≠ b›)

theorem at_coord (u : B → ℝ) (a : B) :
    (realMat (coord H) *ᵥ u) a.val = u a := by
  simp [mulVec,dotProduct,realMat,identity H]

theorem coord_mem (u : B → ℝ) : realMat (coord H) *ᵥ u ∈ V := by
  have hs : columns (coord H) ≤ V := by
    rw [columns,range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact (coord_spec H j).1.elementary.mem
  exact hs ⟨u,rfl⟩

theorem rebuild (hx : x ∈ V) : realMat (coord H) *ᵥ (fun a ↦ x a.val) = x := by
  exact H.sep.ext (coord_mem H _) hx (fun i hi ↦ at_coord H _ ⟨i,hi⟩)

theorem coord_range : columns (coord H) = V := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact coord_mem H v
  · intro hu
    exact ⟨_,rebuild H hu⟩

omit [Fintype ι] in
theorem real_product [Fintype κ] (M : Matrix ι κ ℤ) (v : κ → ℤ) :
    realMat M *ᵥ realVec v = realVec (M *ᵥ v) := by
  ext i
  simp [mulVec,dotProduct,realMat]

/-- A separating set of integer readings forces all coordinates to be integral. -/
theorem integral_on_separating (hv : UnitSpace V) (hs : Separates V S)
    (hx : x ∈ V) (hi : ∀ i ∈ S, ∃ z : ℤ, x i = z) : ∃ q, realVec q = x := by
  obtain ⟨B,hB,H⟩ := chooseBasis hv hs
  choose v he using fun j : B ↦ hi j.val (hB j.property)
  refine ⟨coord H *ᵥ v,?_⟩
  rw [← real_product,show realVec v = fun j ↦ x j.val from funext fun j ↦ (he j).symm]
  exact rebuild H hx

end GroupOptimization.TrimodularIP.Toolkit

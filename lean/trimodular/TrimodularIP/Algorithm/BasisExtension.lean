import TrimodularChallenges.Bits
import TrimodularIP.Algorithm.Vertex

/-!
# Lemma 3.3(a) · Extend the prescribed rows to a tight basis

At this step the rows are in their original orientation. Reorienting
the other tight constraints would only change determinant signs.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function Module Submodule
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
  {J : Finset ι} {b : ι → ℤ}

def tightSet (X : UnitBox ι n) (v : Fin n → ℝ) :=
  {i | X.slack v i = 0 ∨ X.slack v i = 1}

theorem Vertex.spans (hv : X.Vertex v) :
    Submodule.span ℝ ((realMat X.Q).row '' X.tightSet v) = ⊤ := by
  obtain ⟨b,hb⟩ := hv.basis_exists
  let B := realMat (X.basis v b)
  let S := Submodule.span ℝ ((realMat X.Q).row '' X.tightSet v)
  have row (i) : B i ∈ S := by
    change realMat (X.tightMatrix v) (b i) ∈ S
    have hi : realMat X.Q (b i).val ∈ S :=
      Submodule.subset_span ⟨_,(b i).property,rfl⟩
    rw [X.tight_sign]
    split
    · exact hi
    · exact S.neg_mem hi
  rw [eq_top_iff]
  intro x _
  change x ∈ S
  have he : (x ᵥ* B⁻¹) ᵥ* B = x := by
    rw [vecMul_vecMul,nonsing_inv_mul _ (det_isUnit hb),vecMul_one]
  rw [← he,vecMul_eq_sum]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (row i)

omit [Fintype ι] in
theorem Face.tight (h : X.Face J b v) (hb : Pattern J b) :
    (J : Set ι) ⊆ X.tightSet v := by
  intro i hi
  change X.slack v i = 0 ∨ X.slack v i = 1
  rw [h.2 i hi]
  rcases hb i hi with he|he <;> simp [he]

theorem Vertex.extend (hv : X.Vertex v)
    (hJ : LinearIndepOn ℝ (realMat X.Q).row (J : Set ι)) (ht : (J : Set ι) ⊆ X.tightSet v) :
    ∃ f : Fin n → ι, Injective f ∧ (J : Set ι) ⊆ Set.range f ∧
      Set.range f ⊆ X.tightSet v ∧ (X.Q.submatrix f id).det ≠ 0 := by
  let S := hJ.extend ht
  have hi : LinearIndependent ℝ (fun i : S ↦ realMat X.Q i.val) :=
    hJ.linearIndepOn_extend ht
  have hs : Submodule.span ℝ (Set.range (fun i : S ↦ (realMat X.Q).row i.val)) = ⊤ := by
    rw [← Set.image_eq_range (realMat X.Q).row S, hJ.span_image_extend_eq_span_image ht]
    exact hv.spans
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by
    have hc := Module.finrank_eq_card_basis (Basis.mk hi hs.ge)
    simpa using hc)
  let f : Fin n → ι := fun i ↦ (e i).val
  have he : Set.range f = S := by
    ext j
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hj
    obtain ⟨i,hi'⟩ := e.surjective ⟨j,hj⟩
    exact ⟨i,congrArg Subtype.val hi'⟩
  refine ⟨f,Subtype.val_injective.comp e.injective,he.symm ▸ hJ.subset_extend ht,
    he.symm ▸ hJ.extend_subset ht,?_⟩
  have hb : IsUnit (realMat (X.Q.submatrix f id)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp (hi.comp e e.injective))
  have hn := hb.ne_zero
  rw [realMat_det] at hn
  exact_mod_cast hn

end GroupOptimization.TrimodularIP.UnitBox

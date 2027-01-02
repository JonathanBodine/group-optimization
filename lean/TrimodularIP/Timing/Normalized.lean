import TrimodularIP.Timing.ChangeCode

/-!
Correctness of the computed normalizing matrix, including the retained block.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Function Finset Polyhedra IP GroupSFM.Machine PrimeBasis Circuits
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n}

/-- Postcondition of the program, including the retained block used for
the bound on differences of feasible points in Step 2. -/
structure Normalizes (A : Mat ℤ m n) (U : Mat ℤ n n) : Prop where
  unit : IsUnit U.det
  full : Full (A * U)
  minors : ∀ f, |orderedDet (A * U) f| ≤ 3
  small : ∀ i j, |(A * U) i j| ≤ 3
  block : HasBlock (A * U)

theorem normalizes_of_target (h : RankMinors A 3) (hr : (overQ A).rank = n)
    {f : Fin n → Fin m} {B U : Mat ℤ n n} (he : A.submatrix f id = B)
    (hb : B.det ≠ 0) (hd : |B.det| ≤ 3)
    (hu : IsUnit U.det) (ht : B * U = target B hd hb) : Normalizes A U := by
  have hm : FullMinorBound (realMat A) 3 := by
    intro g
    rw [← cast_orderedDet]
    exact_mod_cast minors_of_rank h hr g
  have hs : TrimodularIP.SignedRows (realMat A) (realMat B) := by
    intro i
    exact ⟨f i,1,abs_one,fun j ↦ by rw [← he,one_mul]; rfl⟩
  have hb' : orderedDet A f ≠ 0 := by unfold orderedDet; rwa [he]
  have hf : Full (A * U) :=
    full_iff.mpr ⟨f,abs_pos.mp ((unimodular_preserves A hu f).trans_gt (abs_pos.mpr hb'))⟩
  have hh : (A * U).submatrix f id = B * U := by
    rw [submatrix_mul A U f id id Function.bijective_id,he]
    rfl
  have hh' := fun g ↦ (unimodular_preserves A hu g).trans_le (minors_of_rank h hr g)
  unfold target at ht
  split at ht
  next h₁ =>
    refine ⟨hu,hf,hh',fun i j ↦ ?_,⟨f,.inl (hh.trans ht)⟩⟩
    have he₁ : |(realMat B).det| = 1 := by rw [realMat_det]; exact_mod_cast h₁
    have ht' : U * B = 1 := mul_eq_one_comm.mp ht
    have hprod : TrimodularIP.SignedRows (realMat A) (realMat (A * U) * realMat B) := by
      rw [← realMat_product,Matrix.mul_assoc,ht',Matrix.mul_one]
      exact TrimodularIP.SignedRows.refl _
    have hm' : SquareMinorBound (realMat (A * U)) 3 := by
      simpa [he₁] using hm.tableau (by norm_num) (abs_pos.mp (by rw [he₁]; norm_num)) hs hprod
    have he' : |((A * U) i j : ℝ)| ≤ 3 := hm'.entry i j
    exact_mod_cast he'
  next h₂ =>
    have hp := abs_pos.mpr hb
    have hp' : |B.det| = 2 ∨ |B.det| = 3 := by omega
    let e := hasEntry hp' (rfl : |B.det| = _)
    have hi : residues B |B.det| (pivotRow e) (pivotCol e) ≠ 0 := pick_spec (pick_spec e)
    obtain ⟨hi,hrow,_⟩ := row_spec hp' rfl hi
    exact ⟨hu,hf,hh',small_entry hm hs rfl hp hi hrow ht,
      f,.inr ⟨_,_,_,hp',hi,hrow,hh.trans ht⟩⟩

theorem transformation_spec (hr : (overQ A).rank = n) (h : RankMinors A 3) :
    Normalizes A (transformation A hr h) :=
  normalizes_of_target h hr (f := Greedy.order (overQ A) ∅ hr) rfl
    (block_det hr) (block_bound hr h) (basisChange_spec _ _).1 (basisChange_spec _ _).2

end GroupOptimization.TrimodularIP.Short.Basis

import GeneralDeltaIP.Paper6.SignedArtificial
import GeneralDeltaIP.ReadingProgram.Space

/-! # The largest raw determinant realizes the packing number -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open scoped Classical

variable {t m p : ℕ} {A : Mat ℤ m t}

abbrev ground (A : Mat ℤ m t) : Chart (m+t) where
  m := t
  A := (A.fromRows 1).submatrix finSumFinEquiv.symm id
  R := (1 : Mat ℤ (m+t) (m+t)).submatrix (fun j ↦ finSumFinEquiv (.inr j)) id

theorem left (A : Mat ℤ m t) : (ground A).R * (ground A).A = 1 := by
  ext i j
  simp only [ground,Matrix.mul_apply,submatrix_apply,Matrix.one_apply,id_eq,ite_mul,
    zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Equiv.symm_apply_apply,fromRows_apply_inr]

theorem ground_rows (A : Mat ℤ m t) (i : Fin (m+t)) :
    (ground A).A i ∈ Set.range A ∨ ∃ v, (ground A).A i = unit v := by
  obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin t ≃ Fin (m+t)).surjective i
  cases k with
  | inl k => exact Or.inl ⟨k,by ext; simp only [submatrix_apply,
      Equiv.symm_apply_apply,fromRows_apply_inl,id_eq]⟩
  | inr k =>
    right
    refine ⟨(k,true),?_⟩
    ext i
    simp only [ground,submatrix_apply,Equiv.symm_apply_apply,fromRows_apply_inr,id_eq]
    simp [Matrix.one_apply,unit,Stable.Box.act,eq_comm]

theorem maximum (s : ∀ i, Simple (A i)) (h : LinearIndependent ℚ (overQ A).col)
    (P : Fin p → Finset (Fin t)) (hp : PackIn A univ P) :
    ∃ J : Fin t → Fin m, 2^p ≤ (A.submatrix J id).det.natAbs := by
  have bad (i : Fin p) : ¬ Balanced (physical (ground A).A) (P i) := by
    rintro ⟨x,hx⟩
    apply (hp.2 i).2
    refine ⟨x,fun u v hu hv e ↦ hx u v hu hv ?_⟩
    obtain ⟨ne,⟨k,b⟩,eq⟩ := e
    refine ⟨ne,(finSumFinEquiv (.inl k),b),?_⟩
    rw [← eq]
    ext j
    simp only [Gain.Reading.row,submatrix_apply,Equiv.symm_apply_apply,fromRows_apply_inl,id_eq]
  have large := packBound (ground A) (left A) P hp.1 bad
  rw [← readSpace _ (left A),space,rho_dual] at large
  have pres := presents_transpose (ground A).A (readingRank (left A) ℚ)
  have spec := rho_mem_spectrum (rowSpace (ground A).Aᵀ)
  rw [pres.spectrum_eq] at spec
  obtain ⟨_,I,e⟩ := spec
  have big := (large.trans_eq e.symm).trans (Nat.div_le_self _ _)
  change 2^p ≤ magnitude (ground A).Aᵀ I at big
  rw [magnitude,← transpose_submatrix,det_transpose] at big
  have nz := Int.natAbs_ne_zero.mp (Nat.ne_of_gt
    (lt_of_lt_of_le (by exact Nat.pow_pos (by decide)) big))
  obtain ⟨J,t⟩ := removeUnits h s (B := (ground A).A.submatrix I id)
    (fun k ↦ ground_rows A (I k)) nz
  exact ⟨J,big.trans t⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

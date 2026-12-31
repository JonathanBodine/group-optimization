import GeneralDeltaIP.Lattice.Minors
import GeneralDeltaIP.Replication.Spectrum

/-! # Primitive presentations over arbitrary finite coordinate types

The factorization of the integer row lattice splits off the common
divisor of the maximal minors. Its primitive factor has the original
rational column space and an integral left inverse.
-/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Module Cap Replication

variable {ι : Type} {m n D : ℕ}

theorem Cap.Presents.rank_transpose {A : Matrix (Fin n) ι ℤ} {L : Submodule ℚ (ι → ℚ)}
    (hA : Presents A L) : (overQ Aᵀ).rank = n := by
  rw [overQ,transpose_map,rank_eq_finrank_span_cols,col_transpose,
    finrank_span_eq_card hA.1,Fintype.card_fin]

theorem Lattice.Factorization.presents_primitive {C : Matrix (Fin m) (Fin n) ℤ}
    (F : Lattice.Factorization C) (hr : (overQ C).rank = n) :
    Presents F.Tᵀ (rowSpace Cᵀ) := by
  have ht : Presents F.Tᵀ (rowSpace F.Tᵀ) :=
    ⟨Lattice.independent_of_leftInv F.leftInv ℚ,rfl⟩
  have hle : rowSpace Cᵀ ≤ rowSpace F.Tᵀ := by
    rw [rowSpace_eq_range,rowSpace_eq_range,transpose_map,transpose_map,
      transpose_transpose,transpose_transpose]
    rintro _ ⟨x,rfl⟩
    refine ⟨overQ F.J *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,overQ,← Matrix.map_mul,← F.product]
  exact ⟨ht.1,(Submodule.eq_of_le_of_finrank_le hle
    (ht.dim.trans (presents_transpose C hr).dim.symm).le).symm⟩

namespace Cap

variable [Fintype ι]

/-- Choose an integer presentation with content one and exactly the rank
many rows. The same construction covers rank zero and the empty label set. -/
theorem exists_primitive_presentation (L : Submodule ℚ (ι → ℚ)) :
    ∃ A : Matrix (Fin (finrank ℚ L)) ι ℤ, Presents A L ∧ content A = 1 := by
  obtain ⟨A,hA⟩ := exists_presentation L
  let e := Fintype.equivFin ι
  have hp := presents e.symm.surjective hA
  obtain ⟨F⟩ := Lattice.exists_factorization _ hp.rank_transpose
  have ht := F.presents_primitive hp.rank_transpose
  rw [transpose_transpose,hp.2] at ht
  have h := presents e.surjective ht
  have hi : Function.RightInverse e e.symm := e.symm_apply_apply
  rw [copies_leftInverse L hi] at h
  exact ⟨_,h,(content_copies _ e.surjective).trans F.primitive⟩

/-- The original cap bounds the unnormalized maximal minors of a primitive
presentation. -/
theorem AtMost.exists_primitive {L : Submodule ℚ (ι → ℚ)} (h : AtMost L D) :
    ∃ A : Matrix (Fin (finrank ℚ L)) ι ℤ, Presents A L ∧ content A = 1 ∧
      ∀ I, magnitude A I ≤ D := by
  obtain ⟨A,hA,hc⟩ := exists_primitive_presentation L
  exact ⟨A,hA,hc,by simpa [normalized,hc] using hA.atMost_iff.mp h⟩

end Cap

end GroupOptimization.GeneralDeltaIP

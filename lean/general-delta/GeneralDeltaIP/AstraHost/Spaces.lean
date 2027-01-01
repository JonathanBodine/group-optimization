import GeneralDeltaIP.AstraHost.Axes

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The two spans and their common space -/

variable {m p d n : ℕ}

abbrev ran (A : Mat ℤ d n) := LinearMap.range (overQ A).mulVecLin

theorem ran_sub {A : Mat ℤ d n} {I : Fin p → Fin n} {Y : Finset (Fin n)}
    (h : ∀ i, I i ∈ Y) : ran (A.submatrix id I) ≤ spanAt (overQ A) Y := by
  rw [ran,range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨I i,h i,rfl⟩

theorem ran_le (A : Mat ℤ d n) (B : Mat ℤ n p) : ran (A * B) ≤ ran A := by
  rintro _ ⟨x,rfl⟩
  exact ⟨overQ B *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mapZ]⟩

theorem ran_mem (A : Mat ℤ d n) (i : Fin n) : (overQ A).col i ∈ ran A := by
  rw [ran,range_mulVecLin]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem Board.part_span (B : Board m) (X : Finset (Fin B.n)) :
    ran (B.part X) = spanAt (overQ B.H) X := by
  rw [ran,range_mulVecLin,spanAt]
  change Submodule.span ℚ (Set.range ((overQ B.H).col ∘ X.orderEmbOfFin rfl)) = _
  rw [Set.range_comp,Finset.range_orderEmbOfFin]

namespace Shore

variable (S : Shore m)

theorem sideY : ran S.data.L = spanAt (overQ S.H) S.Y := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← S.toBoard.part_span,← S.retract,Matrix.mul_assoc]
    exact ran_le _ _
  exact (rank_left S.invert.2.2.2).le.trans S.ysize.le

theorem subX : ran S.data.K ≤ spanAt (overQ S.H) S.Yᶜ :=
  ran_sub (I := S.data.ix) S.xsel

theorem common : ran S.data.w = S.joint S.Y := by
  apply Submodule.eq_of_le_of_finrank_le
  · refine le_inf ?_ ?_
    · rw [Data.w,← slots_mul,← S.sideY]
      exact ran_le _ _
    rw [ran,range_mulVecLin,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,h⟩ := S.privateX i
    have eq : (overQ S.data.w).col i = (overQ S.H).col (S.data.J i) -
        overQ S.data.K *ᵥ (fun j ↦ (z j : ℚ)) := by
      have hz := sub_eq_iff_eq_add.mp h.symm
      have hw : S.data.w.col i = S.H.col (S.data.J i) - S.data.K *ᵥ z := by rw [hz,add_sub_cancel_left]
      ext j
      simpa [overQ,mulVec,dotProduct] using congrArg (fun v ↦ (v j : ℚ)) hw
    rw [eq]
    exact (spanAt (overQ S.H) S.Yᶜ).sub_mem (member (S.Yᶜ.orderEmbOfFin_mem _ _))
      (S.subX ⟨_,rfl⟩)
  exact S.dim.le.trans (rank_left S.common_read').ge

theorem sideX : ran S.data.K ⊔ S.joint S.Y = spanAt (overQ S.H) S.Yᶜ := by
  apply le_antisymm (sup_le S.subX inf_le_right)
  change _ ≤ ran S.data.K ⊔ S.joint S.Y
  rw [← S.common,← S.toBoard.part_span,← S.reconstruct,ran,range_mulVecLin,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have e : overQ (S.data.K * S.E + S.data.w * S.V) =
      overQ (S.data.K * S.E) + overQ (S.data.w * S.V) := by ext; simp [overQ]
  rw [e,col_add,Pi.add_apply]
  exact Submodule.mem_sup.mpr ⟨_,ran_le _ _ (ran_mem _ i),_,ran_le _ _ (ran_mem _ i),rfl⟩

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host

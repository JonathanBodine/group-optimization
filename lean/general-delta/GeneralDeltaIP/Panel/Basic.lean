import GeneralDeltaIP.Panel.Rows
import GeneralDeltaIP.Schur.Determinant

/-! # Saturation and a unit full minor after recombination -/

namespace GroupOptimization.GeneralDeltaIP.Panel

open Module Matrix Saturation Replication Schur

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem dim_private [Fintype X] : finrank (ZMod 2) P.side.privateSpace = P.p := by
  have h : LinearIndependent ℚ P.A.row := by
    apply LinearIndependent.of_comp (read ℚ P.I)
    exact linearIndependent_rows_of_det_ne_zero
      (A := P.A.submatrix id P.I) (by rw [P.pivot, det_one]; exact one_ne_zero)
  rw [P.section_eq,finrank_modTwo,Display.space,finrank_span_eq_card h,Fintype.card_fin]

/-- Private words and shared lifts already account for all the dimension.
In particular the exterior need not have a display with an identity block. -/
theorem modTwo_join [Fintype X] [Fintype Y] :
    modTwo (P.join Q) = Trace.glue P.side Q.side := by
  symm
  refine Submodule.eq_of_le_of_finrank_le (P.glue_le_modTwo Q) ?_
  rw [Trace.finrank_glue,dim_private,dim_private,finrank_modTwo,join,Display.space,
    ← rank_eq_finrank_span_row]
  have := (P.matrix Q).rank_le_card_height
  simp only [Fintype.card_sum,Fintype.card_fin] at this
  rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

/-- In the exterior columns on the public and private pivots, only the
lower-left block can differ from the identity matrix. -/
theorem exterior_minor (H : Fin t → Y) (hH : Q.B.submatrix id H = 1) :
    ((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det = 1 := by
  have he : (fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I) =
      fromBlocks (Q.B.submatrix id H) (Q.B.submatrix id Q.I)
        (Q.A.submatrix id H) (Q.A.submatrix id Q.I) := by
    ext (i | i) (j | j) <;> rfl
  rw [he,Q.pivot,Q.clear,hH,det_fromBlocks_zero₁₂,det_one,det_one,one_mul]

theorem unit_minor (h : Q.Exterior) : 1 ∈ magnitudes (P.matrix Q) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨one_ne_zero,Sum.elim (Sum.inl ∘ P.I) (Sum.inr ∘ Sum.elim H Q.I),?_⟩
  rw [matrix,det_block _ _ _ _ _ (by rw [P.pivot,det_one]; exact one_ne_zero),
    P.pivot,det_one,one_mul]
  change |((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det| = 1
  rw [exterior_minor Q H hH,abs_one]

theorem recombination : Recombination :=
  fun P Q ↦ ⟨P.modTwo_join Q,P.unit_minor Q⟩

end GroupOptimization.GeneralDeltaIP.Panel

import GeneralDeltaIP.Pivot.Basis
import GeneralDeltaIP.Lattice.Equations

/-!
# Selecting a basis of row dependencies

The transpose of the residual matrix maps into the kernel and acts
there by a nonzero scalar. A second greedy scan extracts independent
rows from this spanning system, preserving the entry bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} (h : I.Promised Δ)

theorem cast_K :
    overQ (K h) = ((block h).det.natAbs : ℚ) • (1 : Mat ℚ I.m I.m) -
      overQ I.A * overQ (IP.Lattice.numerator (block h)) * overQ (selector h) := by
  rw [K, overQ, overQ, overQ, overQ, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Matrix.one_apply]
  split <;> simp

theorem residual_action {y : Vec ℚ I.m} (hy : y ∈ I.kernel) :
    (overQ (K h))ᵀ *ᵥ y = ((block h).det.natAbs : ℚ) • y := by
  change (overQ I.A)ᵀ *ᵥ y = 0 at hy
  rw [cast_K, transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_mul,
    sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hy, mulVec_zero,
    mulVec_zero, sub_zero]

theorem rowSpace_K : Cap.rowSpace (K h) = I.kernel := by
  rw [Cap.rowSpace_eq_range]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (overQ I.A)ᵀ *ᵥ ((overQ (K h))ᵀ *ᵥ x) = 0
    rw [mulVec_mulVec, ← transpose_mul, overQ, overQ, ← Matrix.map_mul, annihilates]
    simp
  intro y hy
  have hd : ((block h).det.natAbs : ℚ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h)
  refine ⟨((block h).det.natAbs : ℚ)⁻¹ • y, ?_⟩
  change (overQ (K h))ᵀ *ᵥ (((block h).det.natAbs : ℚ)⁻¹ • y) = y
  rw [mulVec_smul, residual_action h hy, inv_smul_smul₀ hd]

theorem rank_K : (overQ (K h)).rank = I.m - I.n := by
  rw [← rank_transpose, rank_eq_finrank_span_cols, col_transpose]
  change Module.finrank ℚ (Cap.rowSpace (K h)) = _
  rw [rowSpace_K]
  exact Lattice.finrank_equations h.1

def equations : Mat ℤ (I.m - I.n) I.m :=
  (K h).submatrix (Greedy.order (overQ (K h)) ∅ (rank_K h)) id

theorem presentation : Cap.Presents (equations h) I.kernel := by
  have hi : LinearIndependent ℚ (overQ (equations h)).row :=
    (Greedy.order_spec _ _ (rank_K h)).2
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [← rowSpace_K h]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ (K h)) ∅ (rank_K h) i, rfl⟩
  have he : Module.finrank ℚ I.kernel = I.m - I.n := Lattice.finrank_equations h.1
  change _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ (equations h)).row))
  rw [he, finrank_span_eq_card hi, Fintype.card_fin]

def data : Data I := ⟨block h, selector h, equations h⟩

theorem valid : (data h).Valid Δ :=
  ⟨block_eq h, nonsingular h, det_le h, presentation h, fun _ _ ↦ K_bound h _ _,
    rows h, rows_injective h, rfl⟩

end GroupOptimization.GeneralDeltaIP.Pivot

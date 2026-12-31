import GeneralDeltaIP.ExportRegular.Fundamental
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Full minors of the stacked matrix

Within each nonsingular minor select an invertible private block.
Its Schur complement consists of exports of fundamental circuits,
so its determinant and the private determinant both have magnitude
at most one.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Export

open Matrix GroupConstrainedIP.MinorBounds

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}

private theorem pivot (f : Fin h ⊕ Fin r → Fin N)
    (hf : ((fromRows M P).submatrix id f).det ≠ 0) :
    ∃ (I : Fin h → Fin N) (J : Fin r → Fin N), (M.submatrix id I).det ≠ 0 ∧
      |((fromRows M P).submatrix id f).det| =
        |((fromRows M P).submatrix id (Sum.elim I J)).det| := by
  let A := (fromRows M P).submatrix id f
  let B := A.map (Int.castRingHom ℚ)
  let C := B.submatrix (Sum.inl : Fin h → Fin h ⊕ Fin r) id
  have nz : B.det ≠ 0 := by
    change (A.map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hf
  have hb : LinearIndependent ℚ B.row :=
    linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr nz))
  have hc : LinearIndependent ℚ Cᵀ.col := hb.comp Sum.inl Sum.inl_injective
  obtain ⟨k, hk⟩ := (independent_iff_square Cᵀ).mp hc
  rw [← transpose_submatrix, det_transpose] at hk
  have hi : Function.Injective k := by
    intro i j he
    by_contra hn
    exact hk (det_zero_of_column_eq hn (by simp [he]))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl k Sum.inl_injective hi
  let J := fun j ↦ f (σ (.inr j))
  have perm : A.submatrix (Equiv.refl _) σ =
      (fromRows M P).submatrix id (Sum.elim (f ∘ k) J) := by
    ext i (j | j)
    · simp [A, hσ]
    · rfl
  refine ⟨f ∘ k, J, ?_, ?_⟩
  · change ((M.submatrix id (f ∘ k)).map fun z ↦ (z : ℚ)).det ≠ 0 at hk
    rwa [← Int.cast_det, Int.cast_ne_zero] at hk
  rw [← perm, abs_det_submatrix_equiv_equiv]

theorem minors (tu : M.IsTotallyUnimodular) (exports : TUExports M P)
    (f : Fin h ⊕ Fin r → Fin N) :
    ((fromRows M P).submatrix id f).det.natAbs ≤ 1 := by
  by_cases hf : ((fromRows M P).submatrix id f).det = 0
  · simp [hf]
  obtain ⟨I, J, hI, he⟩ := pivot f hf
  have inj : Function.Injective (Sum.elim I J) := by
    intro i j eq
    by_contra hn
    have hz : ((fromRows M P).submatrix id (Sum.elim I J)).det = 0 :=
      det_zero_of_column_eq hn (by simp [eq])
    rw [hz, abs_zero, abs_eq_zero] at he
    exact hf he
  have hi : Function.Injective I := fun _ _ e ↦ Sum.inl.inj (inj e)
  have hj (j) : J j ∉ Set.range I := by
    rintro ⟨i, e⟩
    exact Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) e)
  have unit : IsUnit (M.submatrix id I).det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Int.natAbs_pos.mpr hI)
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin h) id I
    rw [← hs]
    cases s <;> decide
  let _ : Invertible (M.submatrix id I) := invertibleOfIsUnitDet _ unit
  choose z circ exp using fun j ↦ fundamental tu hi (hj j) P
  let D := Matrix.of fun i j ↦ (P *ᵥ z j) i
  have hd : D.det.natAbs ≤ 1 := by
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype D).mp (exports z circ) (Fin r) id id
    rw [submatrix_id_id] at hs
    rw [← hs]
    cases s <;> decide
  have block : (fromRows M P).submatrix id (Sum.elim I J) =
      fromBlocks (M.submatrix id I) (M.submatrix id J)
        (P.submatrix id I) (P.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  have res : P.submatrix id J - P.submatrix id I * ⅟(M.submatrix id I) *
      M.submatrix id J = D := by
    ext i j
    exact (congrFun (exp j) i).symm
  rw [block, det_fromBlocks₁₁, res] at he
  have eq := congrArg Int.natAbs he
  rw [Int.natAbs_abs, Int.natAbs_abs, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp unit,
    one_mul] at eq
  exact eq.trans_le hd

end GroupOptimization.GeneralDeltaIP.Flow.Export

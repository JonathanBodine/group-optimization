import GeneralDeltaIP.StackedBound.Results

/-! # Bounding a pivot after adjoining scaled coordinate rows -/

namespace GroupOptimization.GeneralDeltaIP.Gain.StackedBound

open Matrix Finset Equiv

private theorem supported_perm {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (nz : B.det ≠ 0) : ∃ σ : Perm ι, ∀ i, B i (σ i) ≠ 0 := by
  by_contra! h
  apply nz
  rw [← det_transpose, det_apply]
  apply sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := h σ
  rw [prod_eq_zero (mem_univ i) (by exact hi), smul_zero]

/-- A nonzero term in the determinant pairs each added row with its unique
pivot column. Moving those columns to the right leaves a full minor of T. -/
theorem pivot_cap {N h q r a D : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {I : Fin q → Fin N} (ht : ∀ J, (T.submatrix id J).det.natAbs ≤ D)
    (hp : K.submatrix id I = (a : ℤ) • 1)
    (hs : ∃ f : Fin r → Fin q, W = K.submatrix f id)
    (e : Fin h ⊕ Fin r → Fin q) :
    ((fromRows T W).submatrix id (I ∘ e)).det.natAbs ≤ D * a^r := by
  obtain ⟨f, rfl⟩ := hs
  let B := (fromRows T (K.submatrix f id)).submatrix id (I ∘ e)
  change B.det.natAbs ≤ _
  by_cases hz : B.det = 0
  · simp [hz]
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    exact hz (det_zero_of_column_eq ne (fun k ↦ by simp [B, eq]))
  have row (i : Fin r) (j : Fin h ⊕ Fin r) :
      B (.inr i) j = if f i = e j then (a : ℤ) else 0 := by
    change K (f i) (I (e j)) = _
    simpa [Matrix.one_apply] using congrFun (congrFun hp (f i)) (e j)
  obtain ⟨σ, ok⟩ := supported_perm B hz
  have matchRow (i : Fin r) : f i = e (σ (.inr i)) := by
    by_contra ne
    exact ok (.inr i) (by simp [row, ne])
  let J := I ∘ e ∘ σ ∘ Sum.inl
  let L := I ∘ e ∘ σ ∘ Sum.inr
  have block : B.submatrix id σ =
      fromBlocks (T.submatrix id J) (T.submatrix id L) 0 ((a : ℤ) • 1) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [row, matchRow, inj.eq_iff]
    · change B (.inr i) (σ (.inr j)) = ((a : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) i j
      rw [Matrix.smul_apply]
      simp [row, matchRow, inj.eq_iff, Matrix.one_apply]
  have hd : (B.submatrix id σ).det = (Perm.sign σ : ℤ) * B.det := det_permute' σ B
  rw [block, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  have eq := congrArg Int.natAbs hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
    Int.natAbs_of_isUnit (Units.isUnit _), one_mul] at eq
  exact eq.symm.le.trans (Nat.mul_le_mul_right _ (ht J))

end GroupOptimization.GeneralDeltaIP.Gain.StackedBound

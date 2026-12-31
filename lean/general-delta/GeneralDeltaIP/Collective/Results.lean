import GeneralDeltaIP.Collective.Cone
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.LiftPad.Results
import GeneralDeltaIP.ResidualRank.Results

/-! # A price annihilating the cone forces gain rank loss

A real vector on the restricted columns extends by zeros. On the
collective support the shift lemma makes this extension a difference
of cone points. Apply the price and pass to the rational perpendicular.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Binary

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {a : Fin r → ℤ}

private theorem pad_real (F : Finset (Fin N)) (y : Fin F.card → ℝ) :
    ∃ x, On F x ∧ x ∘ F.orderEmbOfFin rfl = y := by
  let e := F.orderIsoOfFin rfl
  let x := fun i ↦ if h : i ∈ F then y (e.symm ⟨i, h⟩) else 0
  refine ⟨x, fun i hi ↦ by simp [x, hi], ?_⟩
  funext i
  change x (e i).val = y i
  simp [x, (e i).property]

private theorem annihilates
    (zero : ∀ x, Cone T F x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0)
    {y : Fin (collective T F).card → ℝ}
    (ker : realMatrix (restrictCols (collective T F) T) *ᵥ y = 0) :
    realGain a ⬝ᵥ (realMatrix (restrictCols (collective T F) W) *ᵥ y) = 0 := by
  obtain ⟨x, hx, rfl⟩ := pad_real _ y
  rw [restrict_real T hx] at ker
  rw [restrict_real W hx]
  obtain ⟨z, hz, add⟩ := collective_shift hx ker
  have eq := zero _ add
  rwa [mulVec_add, dotProduct_add, zero _ hz, add_zero] at eq

private theorem cast_kernel_real {y : Fin N → ℚ}
    (ker : T.map (Int.castRingHom ℚ) *ᵥ y = 0) :
    realMatrix T *ᵥ (fun i ↦ (y i : ℝ)) = 0 := by
  funext i
  have eq := congrArg (fun z : ℚ ↦ (z : ℝ)) (congrFun ker i)
  simpa [realMatrix, mulVec, dotProduct] using eq

private theorem row_of_annihilates
    (zero : ∀ y, realMatrix T *ᵥ y = 0 → realGain a ⬝ᵥ (realMatrix W *ᵥ y) = 0) :
    (fun i ↦ ((a ᵥ* W) i : ℚ)) ∈ Cap.rowSpace T := by
  rw [← dual_dual (Cap.rowSpace T)]
  apply mem_dual.mpr
  intro y hy
  rw [Cap.dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply] at hy
  have eq := zero _ (cast_kernel_real hy)
  rw [dotProduct_mulVec] at eq
  rw [dotProduct_comm]
  suffices h : (((fun i ↦ ((a ᵥ* W) i : ℚ)) ⬝ᵥ y : ℚ) : ℝ) = 0 by exact_mod_cast h
  simpa [realMatrix, realGain, vecMul, dotProduct] using eq

theorem collectiveLoss : CollectiveLoss := by
  intro N h r T W F a ha zero
  apply gainRank_lt _ a ha
  exact row_of_annihilates (W := restrictCols (collective T F) W) (a := a)
    (fun _ ker ↦ annihilates zero ker)

end GroupOptimization.GeneralDeltaIP.Gain

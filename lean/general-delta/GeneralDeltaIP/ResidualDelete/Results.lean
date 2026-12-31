import GeneralDeltaChallenges.Residual
import GeneralDeltaIP.ResidualRank.Results
import GeneralDeltaIP.Cap.Presentation

/-! # Deleting the support of a sparse residual -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

/-- The nonzero gain combination lies in the TU row space after deleting
the columns carrying its residual.  The original row coefficients still
witness membership after the remaining columns are reindexed. -/
theorem sparse_drop (sparse : SparseResidual) {N h r K : ℕ}
    {T : Matrix (Fin h) (Fin N) ℤ} (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (tu : T.IsTotallyUnimodular) (a : Fin r → ℤ) (ha : a ≠ 0)
    (small : ∀ x : Fin F.card → ℝ, (∀ i, |x i| ≤ 1) →
      realMatrix (restrictCols F T) *ᵥ x = 0 →
      realGain (a ᵥ* restrictCols F W) ⬝ᵥ x ≤ (K : ℝ)) :
    ∃ S : Finset (Fin N), S.card ≤ K ∧ gainRank T W (F \ S) < r := by
  obtain ⟨z, hz, dep⟩ := sparse (restrictCols F T) (tu.submatrix id (F.orderEmbOfFin rfl))
    (a ᵥ* restrictCols F W) K small
  let R := univ.filter fun i ↦ z i ≠ 0
  let S := R.image (F.orderEmbOfFin rfl)
  let G := F \ S
  refine ⟨S, card_image_le.trans hz, gainRank_lt G a ha ?_⟩
  rw [Cap.rowSpace_eq_range] at dep ⊢
  obtain ⟨c, hc⟩ := dep
  refine ⟨c, funext fun i ↦ ?_⟩
  have mem : G.orderEmbOfFin rfl i ∈ F ∧ G.orderEmbOfFin rfl i ∉ S :=
    mem_sdiff.mp (G.orderEmbOfFin_mem rfl i)
  obtain ⟨j, hj⟩ : ∃ j, F.orderEmbOfFin rfl j = G.orderEmbOfFin rfl i := by
    change G.orderEmbOfFin rfl i ∈ Set.range (F.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact mem.1
  have zero : z j = 0 := by
    by_contra nz
    exact mem.2 (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, nz⟩, hj⟩)
  have eq := congrFun hc j
  change ((T.map (Int.castRingHom ℚ))ᵀ *ᵥ c) (F.orderEmbOfFin rfl j) =
    (((a ᵥ* W) (F.orderEmbOfFin rfl j) - z j : ℤ) : ℚ) at eq
  rw [zero, sub_zero, hj] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Gain

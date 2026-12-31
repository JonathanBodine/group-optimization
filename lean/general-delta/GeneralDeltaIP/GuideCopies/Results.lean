import GeneralDeltaIP.GuideCopies.Distance
import GeneralDeltaIP.Reading.Binary
import GeneralDeltaIP.Pricing.WeightsMath

/-! # Carrying a supplied comparison through a binary row window -/

namespace GroupOptimization.GeneralDeltaIP

open Module GroupSFM Replication
open GroupOptimization.GeneralDeltaIP.Lattice

/-- The copied pivot equations and comparison rows are images under
the same linear map. Their distance and the dimension of their sum
cannot increase. Even a zero-width interval retains one pinned copy,
so the comparison rows stay independent. -/
theorem KernelGuide.guided {k a Δ : ℕ} {I : Instance} {h : ℕ}
    {T : Matrix (Fin h) (Fin I.m) ℤ} (g : KernelGuide k a I T)
    {F : Pivot.Data I} {R : Labelling.{0} I.n}
    (hf : F.Valid Δ) (hr : IsTable F.B R) (hi : I.Promised Δ) (Q : Window.Query I Δ) :
    Pricing.Guided Δ Δ k a (Pricing.compress (F.binary R Q))
      (T.submatrix id (Bits.label (width Q.lower Q.upper))) := by
  let π := Bits.label (width Q.lower Q.upper)
  have hπ : Function.Surjective π := Bits.label_surjective _
  have he := presents hπ hf.presentation
  have ht := presents hπ (show Cap.Presents T (Cap.rowSpace T) from ⟨g.basis, rfl⟩)
  have ok := (F.binary_eligible hf hr hi g.binaryDistance Q).compress
  refine ⟨ok.full, Cap.rho_le_iff.mpr ok.cap, ok.order, ok.pins, ok.integral,
    ht.1, g.tu.submatrix id π, ?_, ?_⟩
  · change Binary.distance (Cap.rowSpace (F.H.submatrix id π))
      (Cap.rowSpace (T.submatrix id π)) ≤ k
    rw [he.2, ht.2]
    exact (Binary.distance_map_le _ _ (read ℚ π)).trans g.near
  · change finrank ℚ ↥(Cap.rowSpace (F.H.submatrix id π) ⊔
      Cap.rowSpace (T.submatrix id π)) ≤ h + a
    rw [he.2, ht.2, copies, copies, ← Submodule.map_sup]
    exact (Submodule.finrank_map_le _ _).trans g.excess

end GroupOptimization.GeneralDeltaIP

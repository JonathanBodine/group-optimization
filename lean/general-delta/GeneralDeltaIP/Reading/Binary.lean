import GeneralDeltaIP.Reading.Box
import GeneralDeltaIP.Pricing.Size
import GeneralDeltaIP.Replication.Spectrum

/-!
# Correctness of the binary call for a row pivot

The cap is controlled by the normalized minors of the equations. The
possibly larger quotient used by this call affects only the group order.
-/

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix GroupSFM GroupOptimization.GeneralDeltaIP.Lattice Pricing Replication

variable {I : Instance} {Δ a : ℕ} (F : Data I) {R : Labelling.{0} I.n}

theorem binary_eligible (hF : F.Valid Δ) (hR : IsTable F.B R) (hi : I.Promised Δ)
    (ha : d₂ I.kernel ≤ a) (Q : Window.Query I Δ) :
    Eligible Δ Δ a (F.binary R Q) := by
  let π := Bits.label (width Q.lower Q.upper)
  have hπ : Function.Surjective π := Bits.label_surjective _
  have hp := presents hπ hF.presentation
  refine ⟨hp.1, ?_, ?_, hR.1.trans_le hF.det_le,
    replicate_pins (F.box R Q) (width Q.lower Q.upper), fun _ ↦ rfl⟩
  · change Cap.AtMost (Cap.rowSpace (F.H.submatrix id π)) Δ
    rw [hp.2, atMost_copies_iff hπ]
    exact (equations_atMost (C := I.A) hi.1 hi.2).mono (Nat.div_le_self _ _)
  · change d₂ (Cap.rowSpace (F.H.submatrix id π)) ≤ a
    rw [hp.2, d₂_copies hπ]
    exact ha

theorem binary_correct (hF : F.Valid Δ) (hR : IsTable F.B R) {Q : Window.Query I Δ}
    (hQ : Q.Valid) (z : IP.Answer (Bits.total (width Q.lower Q.upper)))
    (hz : (F.binary R Q).problem.Correct z) :
    match z with
    | .infeasible => Q.Best none
    | .optimal y => Q.Best (some (F.decode (Q.lower + Bits.collect (width Q.lower Q.upper) y)))
    | .unbounded _ _ => False := by
  have hb := Bits.correct_recover (F.window R Q hQ) z hz
  cases z with
  | infeasible => exact fun _ hv ↦ hb _ (F.box_encode hF hR hQ hv)
  | optimal y => exact F.box_optimal hF hR hQ hb
  | unbounded x d =>
    exact Bits.not_unbounded (D := F.box R Q) (w := width Q.lower Q.upper) x d hz

end GroupOptimization.GeneralDeltaIP.Pivot.Data

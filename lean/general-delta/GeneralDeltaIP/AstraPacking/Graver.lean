import GeneralDeltaChallenges.AstraPackingGraver
import GeneralDeltaIP.AstraPacking.Copies
import GeneralDeltaIP.PartPinning.TU
import GeneralDeltaIP.ThinLift.Results

/-! # Corollary 17.12 via the uniform lift on a restricted copy support -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

theorem allCopies {d : ℕ} (r : ℕ) (hd : 0 < d) :
    ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 0 < L ∧ ∀ {N h : ℕ}
      (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → CopyTest T W ε L := by
  obtain ⟨δ,L,hδ,hL,solve⟩ := thinReduction r d 0 (generalLift r _ (roundCap_pos r hd))
  refine ⟨min δ 1,L,lt_min hδ zero_lt_one,min_le_right ..,hL,?_⟩
  intro N h T W b n π surj τ t U V σ s J _ _ x p on small ker lev
  have stack : BoundedStack (signedCols U σ) (signedCols V σ) d :=
    (((b.copies surj).reorient t).reorient s)
  obtain ⟨z,hz,hb,ht,hw⟩ := solve _ _ stack J ∅ le_rfl (eq_rank_le _ _) x p on
    (fun i ↦ ⟨(small i).1,(small i).2.trans (min_le_left ..)⟩) ker lev
  rw [sdiff_empty] at hz
  exact ⟨z,hz,hb,ht,hw⟩

theorem graver : Graver := by
  intro r d hr hd
  obtain ⟨ε,L,hε,h,hL,t⟩ := allCopies r hd
  obtain ⟨B,hB,q⟩ := copies r L ε hr hL hε h
  exact ⟨(2*B*B.factorial)^r,pow_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) _,
    fun T W s ↦ (q T W (t _ _ s)).2.2⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking
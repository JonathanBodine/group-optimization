import GeneralDeltaIP.FullWidth.Directional
import GeneralDeltaIP.ResidualDelete.Results
import GeneralDeltaIP.SiteRestriction.Results
import GeneralDeltaIP.FullRestriction.Results
import GeneralDeltaIP.SparseResidual.Results

/-!
# Robust rank forces large integer width

Pull the price test back to the supported columns. A narrow direction
would have a sparse representative modulo the equation rows. Removing
its support would eliminate that direction.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem fullWidth : FullWidth := by
  intro d K _
  let δ := 1 / (2 * (d.factorial : ℝ))
  have pos : 0 < δ := by
    have := Nat.factorial_pos d
    unfold δ
    positivity
  obtain ⟨c,large⟩ := exists_nat_gt (K / δ)
  refine ⟨c,?_⟩
  intro N h r T W s F robust interior
  obtain ⟨y,hy⟩ := interior
  obtain ⟨t,U,hu,stack⟩ := fullRestriction T W s F (by simpa using robust ∅ (by simp))
  rw [sites_restrict T W F U hu]
  by_contra bad
  unfold Wide at bad
  push Not at bad
  obtain ⟨a,ha,narrow⟩ := bad
  have price (x : Fin F.card → ℝ) (hx : ∀ i, |x i| ≤ 1)
      (ht : realMatrix (restrictCols F T) *ᵥ x = 0) :
      realGain (a ᵥ* restrictCols F W) ⬝ᵥ x ≤ (c : ℝ) := by
    obtain ⟨u,hu',v,hv,le⟩ := width_price (W := restrictCols F W) stack.tu stack.full
      (hy.restrict U hu) a x hx (real_kernel_mono hu.le ht)
    have bound := le.trans_lt (narrow u hu' v hv)
    exact ((lt_div_iff₀ pos).mpr ((mul_comm ..).trans_lt bound)).le.trans large.le
  obtain ⟨S,hc,loss⟩ := sparse_drop sparseResidual W F s.tu a ha price
  exact loss.ne (robust S hc)

theorem widthReduction : WidthReduction := by
  intro residue r d Q hr hd hQ K hK
  obtain ⟨H,hH,test⟩ := residue r d Q hr hd hQ K hK
  obtain ⟨c,wide⟩ := fullWidth d H hH
  refine ⟨c,?_⟩
  intro N h T W s F robust interior
  have full := wide T W s F robust interior
  obtain ⟨y,hy⟩ := interior
  obtain ⟨t,U,hu,stack⟩ := fullRestriction T W s F (by simpa using robust ∅ (by simp))
  rw [sites_restrict T W F U hu] at full ⊢
  exact test U (restrictCols F W) stack ⟨_,hy.restrict U hu⟩ full

end GroupOptimization.GeneralDeltaIP.Gain

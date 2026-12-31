import GeneralDeltaIP.InteriorHull.Comparison
import GeneralDeltaIP.FlatHits.Results

/-! # From large residue width to interior recovery -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem interiorViaWidth : InteriorViaWidth := by
  intro flat width r d hr hd split
  obtain ⟨B,hB,give⟩ := split
  let Q := modulus r 1 B d
  have pos : 0 < Q :=
    Nat.mul_pos (by omega : 0 < 4 * (r+1)) (period_pos (by decide : 0 < 1) hB d)
  have dvd : B * B.factorial ∣ Q := by
    unfold Q modulus period
    simp only [one_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  obtain ⟨K,hK,hits⟩ := flatHits flat r Q pos _ (Hull.frac_pos d)
  obtain ⟨c,w⟩ := width r d Q hr hd pos K hK
  refine ⟨c,Q,pos,?_⟩
  intro N h T W st F robust x p onF margin ht hw
  have face : InFace T F d x := ⟨onF,margin,ht⟩
  have ht' := w T W st F robust ⟨x,face⟩
  have sp := give T W le_rfl st.tu st.full st.pivot st.bound
  have closed := gridInterpolation T W (by omega) hB hd sp st F
  have inside := Hull.inside st face sp hB dvd pos closed
    (hits _ (sites_finite T W F Q) ht')
  have eq : realGain ((Q : ℤ) • p) = realMatrix W *ᵥ x := by
    rw [hw]
    ext
    simp [realGain]
  obtain ⟨y,_,yb,yt,yw⟩ := closed p (eq.symm ▸ inside)
  exact ⟨y,yb,yt,yw⟩

end GroupOptimization.GeneralDeltaIP.Gain

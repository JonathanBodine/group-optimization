import TrimodularIP.Rounding.BatchStep

/-! # The last good batch in Lemma 8.9, at the actual target height -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching.System
open Circuits Matrix Finset
open scoped Classical
variable {ι κ : Type} {n R : ℕ} {T : ℝ}
variable [Fintype ι] [Fintype κ] {X : System ι κ n} {s b : Rays n} {w : Fin n → ℝ}

private theorem represent (X : System ι κ n) (y : Fin n → ℝ) :
    ∃ a : ι ⊕ κ → ℝ, ∑ i, |a i| ≤ 3 ∧
      ∀ x, OnSupportFace X.D y x → X.H x = a ⬝ᵥ (stacked X.D X.F *ᵥ x) := by
  obtain ⟨j, v, hv, he⟩ := X.row
  refine ⟨Pi.single j v, ?_, fun x _ ↦ by rw [single_dotProduct, he]⟩
  rw [Finset.sum_eq_single j]
  · simpa using hv
  · intro i _ hi
    simp [hi]
  · simp

/-- Apply Lemma 8.2 with b = q₀, retaining the exact height on both sides. -/
theorem weighted_form_bound (hI : IntegralWeightBound X.D X.F X.γ R)
    (hno : NoCheapTarget X.D X.F X.γ X.L)
    (hcharged : ∀ r, X.H (realVec r) = X.q → Charged X.γ r)
    (ht : 0 < T) (hrows : ∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 2)
    (hloss : X.L w ≤ 2) (hok : X.ListOK s)
    (hle : realMat X.D *ᵥ ((1/T) • totalVec s) ≤ realMat X.D *ᵥ w)
    (hb : b ≤ s) (hg : Good X.D X.H X.q b) :
    X.q * b.card / T = X.H ((1/T) • totalVec b) ∧
      X.H ((1/T) • totalVec b) ≤ 100 / 6 * (X.q * R + 18) := by
  have hd : 0 < 1 / T := by positivity
  let y := (1/T) • totalVec b
  obtain ⟨hn, _, he⟩ := (hok.subset hb).sum
  have hnonneg : 0 ≤ realMat X.D *ᵥ y := by
    unfold y
    rw [mulVec_smul]
    exact smul_nonneg hd.le hn
  have hbelow : realMat X.D *ᵥ y ≤ realMat X.D *ᵥ w := by
    apply le_trans _ hle
    unfold y
    rw [mulVec_smul, mulVec_smul]
    exact smul_le_smul_of_nonneg_left (positionRaySum_le hok.rays hb) hd.le
  have hh (r) (hr : PositionRay X.D r) (hf : OnSupportFace X.D y (realVec r)) :
      (Charged X.γ r → X.H (realVec r) ≤ X.q) ∧
      (¬Charged X.γ r → X.H (realVec r) = 0) := by
    have hface : OnSupportFace X.D (totalVec b) (realVec r) := by
      refine ⟨hf.1, fun i hi ↦ hf.2 i ?_⟩
      simp [y, mulVec_smul, hi]
    have hq0 : 0 ≤ X.q := le_trans zero_le_one X.height
    rcases hg r hr hface with h0 | hq'
    · exact ⟨fun _ ↦ h0.le.trans hq0, fun _ ↦ h0⟩
    · exact ⟨fun _ ↦ hq'.le, fun hnot ↦ (hnot (hcharged r hq')).elim⟩
  refine ⟨?_, ?_⟩
  · rw [map_smul, smul_eq_mul, he, one_div, div_eq_inv_mul]
  · have hbound := realPackingBound X.rows X.tu hI X.price hno hrows hloss hnonneg hbelow
      (le_trans zero_le_one X.height) hh (represent X y)
    simpa only [show (6 : ℝ) * 3 = 18 by norm_num] using hbound

/-- The last display of the proof. The size guaranteed by extraction yields
the lower bound with q₀, including the factor two for negative gains. -/
theorem final_height_estimate {c : ℝ} (hc : 0 < c)
    (hI : IntegralWeightBound X.D X.F X.γ R)
    (hno : NoCheapTarget X.D X.F X.γ X.L)
    (hcharged : ∀ r, X.H (realVec r) = X.q → Charged X.γ r)
    (hT : 1 ≤ T) (hrows : ∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 2)
    (hloss : X.L w ≤ 2) (hok : X.ListOK s)
    (hle : realMat X.D *ᵥ ((1/T) • totalVec s) ≤ realMat X.D *ᵥ w)
    (hb : b ≤ s) (hg : Good X.D X.H X.q b)
    (hm : T^2 ≤ 2 * (s.card : ℝ)) (hs : batchSize c s.card ≤ b.card) :
    X.q * c * Real.sqrt (Real.log T) ≤ X.H ((1/T) • totalVec b) ∧
      X.H ((1/T) • totalVec b) ≤ 100 / 6 * (X.q * R + 18) := by
  have hT' := zero_lt_one.trans_le hT
  obtain ⟨he,hu⟩ := weighted_form_bound hI hno hcharged hT' hrows hloss hok hle hb hg
  refine ⟨?_,hu⟩
  have hm' : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hlog := Real.log_nonneg hT
  have hl : 2 * Real.log T ≤ Real.log (2 * (s.card : ℝ)) := by
    have h := Real.log_le_log (pow_pos hT' 2) hm
    simpa [Real.log_pow] using h
  have hb' : T * Real.sqrt (Real.log T) ≤ Real.sqrt ((s.card : ℝ) * Real.log (2 * (s.card : ℝ))) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt (mul_nonneg hm' (by linarith))]
    linarith [mul_le_mul_of_nonneg_right hm hlog, mul_le_mul_of_nonneg_left hl hm']
  rw [← he, le_div_iff₀ hT']
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (le_trans zero_le_one X.height))
  unfold batchSize
  rw [show X.q * c * Real.sqrt (Real.log T) * T =
    X.q * (c * (T * Real.sqrt (Real.log T))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' hc.le)
    (le_trans zero_le_one X.height)

end GroupOptimization.TrimodularIP.Batching.System

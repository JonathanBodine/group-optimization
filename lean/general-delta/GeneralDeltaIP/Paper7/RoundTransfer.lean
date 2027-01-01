import GeneralDeltaChallenges.Paper7Rounding
import GeneralDeltaIP.PinLift.Results
import GeneralDeltaIP.PartPinning.TU

/-! # Transferring a rounding theorem with only the joint minor bound

These variants of the `PinLift` lemmas avoid assuming a bound on minors
of the equation block. Only its restricted row space must have cap one.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Cap Replication Finset Gain
open private project_cap from GeneralDeltaIP.PinLift.Bounds

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private theorem stack_minors (s : MaxMinors (fromRows T W) d) : MaxMinors (stack T W) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    refine ⟨I ∘ finSumFinEquiv.symm, ?_⟩
    rw [← StackedBound.pivot_det]
    simpa [Function.comp_def] using hi
  intro J
  rw [← StackedBound.pivot_det]
  exact s.bound _

private theorem joint_cap (s : MaxMinors (fromRows T W) d) : rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  rw [← Complement.stack_space]
  exact (stack_minors s).cap

private theorem restricted_cap (s : MaxMinors (fromRows T W) d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  have eq : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) (F.orderEmbOfFin rfl) := by
    rw [copies, Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T _) (span_read W _)
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans (joint_cap s))

private theorem divide {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}
    (s : MaxMinors (fromRows T W) d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y, hx i hi]
  have ht : realMatrix T *ᵥ y = 0 := by simp [y, mulVec_smul, hT]
  have hw : realMatrix W *ᵥ y = realGain p := by
    unfold y
    rw [mulVec_smul, hW, inv_smul_smul₀ hk]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z, hz, he⟩ := basicLift _ s F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z, hz, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

private theorem round_support {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : ClassRounds TUFamily a d ε L) (hL : 0 < L) (s : MaxMinors (fromRows T W) d)
    (hd : 0 < d) (rank : gainRank T W F ≤ a) (fits : Fits TUFamily (restrictCols F T))
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z, hz, zt, zw⟩ := divide s hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw, zw, Nat.cast_mul, mul_smul]
    ext
    simp [realGain]
  obtain ⟨y, hy, yt, yw⟩ := solve.transfer ((show rho _ ≤ 1 from fits).trans hd) (restricted_cap s F)
    rank fits (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx, restrict_int W hz]; exact eq)
  obtain ⟨v, hv, bv, ev⟩ := pad_word F y hy
  refine ⟨v, hv, bv, ?_, ?_⟩
  · rw [← restrict_int T hv, ev]
    exact yt
  rw [← restrict_int W hv, ev, yw, restrict_int W hz, zw, Nat.cast_mul, mul_smul]

/-- Theorem 7.6(1). Dilation controls total exceptional mass, so this
variant of small deletion is independent of the number of exceptions. -/
theorem sectionRounding : SectionRounding := by
  intro r d _ hd
  obtain ⟨ε, L, hε, hL, solve⟩ := regularLift r d hd
  obtain ⟨m, large⟩ := exists_nat_gt (1 / ε)
  have hm := (one_div_pos.mpr hε).trans large
  have small : 1 / (m : ℝ) ≤ ε :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp large).le)
  have hd' : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  let δ := 1 / (2 * (d.factorial : ℝ))
  have pos : 0 < δ := by unfold δ; positivity
  have lt : δ < 1 / (d.factorial : ℝ) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have le : δ ≤ 1 := lt.le.trans ((div_le_one (by positivity : 0 < (d.factorial : ℝ))).mpr hd')
  have one : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m by exact_mod_cast (show 0 < m by exact_mod_cast hm))
  refine ⟨δ / m,L*d.factorial,div_pos pos hm,(div_le_one hm).mpr (le.trans one),
    Nat.mul_pos hL (Nat.factorial_pos d), ?_⟩
  intro N h T W st H P _ cap x p hx box load ht hw
  have upper (i) : (m : ℝ) * x i ≤ 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hm).mp (box i).2).trans le
  obtain ⟨y,hy,hc,ha,hu,gap⟩ := basicBox.scaled st H P x _ m hx
    (fun i => ⟨(box i).1,upper i⟩) (stacked_reading ht hw)
  rw [← mul_sum, mul_comm] at hu
  have total := (hu.trans ((le_div_iff₀ hm).mp load)).trans_lt lt
  have deleted (i) (hi : i ∈ P) : y i = 0 := by
    by_contra hn
    exact total.not_ge ((gap i hn).trans (single_le_sum (fun j _ => (hc j).1) hi))
  let z := (1 / (m : ℝ)) • y
  have hz : On (H \ P) z := by
    intro i hi
    have zero : y i = 0 := by
      by_cases hF : i ∈ H
      · exact deleted i (by_contra fun hs => hi (mem_sdiff.mpr ⟨hF,hs⟩))
      exact hy i hF
    simp [z,zero]
  have bounds (i) : 0 ≤ z i ∧ z i ≤ ε := by
    have hpos := one_div_pos.mpr hm
    exact ⟨mul_nonneg hpos.le (hc i).1,(mul_le_of_le_one_right hpos.le (hc i).2).trans small⟩
  have eq : realMatrix (fromRows T W) *ᵥ z = realMatrix (fromRows T W) *ᵥ x := by
    unfold z
    rw [mulVec_smul,ha,one_div,inv_smul_smul₀ hm.ne',stacked_reading ht hw]
  obtain ⟨zt,zw⟩ := split_reading (eq.trans (stacked_reading ht hw))
  exact round_support (a := r) solve hL st hd (eq_rank_le _ _) cap z p hz bounds zt zw

end GroupOptimization.GeneralDeltaIP.Paper.S7

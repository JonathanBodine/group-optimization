import GeneralDeltaIP.ThinLift.Divide
import GeneralDeltaIP.ThinLift.Transfer
import GeneralDeltaIP.BasicBox.Results
import GeneralDeltaIP.LiftPad.Results
import GeneralDeltaIP.LiftRestriction.Results

/-! # Rounding after deletion and rank loss

Delete the prescribed set in the real box. Divide all remaining
readings by the requested modulus, clear d! on that support, then
apply the compressed solver and extend the answer by zeros.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem Rounds.support {N h r a d L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : Rounds a (roundCap a d) ε L) (hL : 0 < L) (s : BoundedStack T W d)
    (rank : gainRank T W F ≤ a) (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z,hz,zt,zw⟩ := s.divide hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw,zw,Nat.cast_mul,mul_smul]
    ext
    simp [realGain]
  obtain ⟨y,hy,yt,yw⟩ := solve.transfer (s.tu.submatrix id π) (s.restricted_cap F)
    rank (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx,restrict_int W hz]; exact eq)
  obtain ⟨v,hv,bv,ev⟩ := pad_word F y hy
  refine ⟨v,hv,bv,?_,?_⟩
  · rw [← restrict_int T hv,ev]
    exact yt
  rw [← restrict_int W hv,ev,yw,restrict_int W hz,zw,Nat.cast_mul,mul_smul]

theorem thinReduction : ThinReduction := by
  intro a d c lift
  obtain ⟨ε,L,hε,hL,solve⟩ := lift
  obtain ⟨δ,hδ,del⟩ := smallDeletion d c ε hε
  refine ⟨δ,L * d.factorial,hδ,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W s F S hc rank x p hx box ht hw
  obtain ⟨y,hy,by',eq⟩ := del _ s.minors F S hc x _ hx box (stacked_reading ht hw)
  obtain ⟨yt,yw⟩ := split_reading eq
  exact Rounds.support solve hL s rank y p hy by' yt yw

theorem smallLift_zero (d : ℕ) : SmallLift 0 d := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro N h r T W hr s x p hx ht hw
  obtain rfl := Nat.eq_zero_of_le_zero hr
  exact ⟨0,fun _ ↦ Or.inl rfl,mulVec_zero _,funext fun i ↦ Fin.elim0 i⟩

end GroupOptimization.GeneralDeltaIP.Gain

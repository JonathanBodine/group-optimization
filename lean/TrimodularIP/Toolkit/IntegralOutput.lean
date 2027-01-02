import TrimodularIP.Toolkit.Timed

/-! # Integrality of the coefficients returned by the rational program in Lemma 2.1(c) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Circuits Representatives Program
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {z : Vec ℤ n} {v : Fractions n} {D : ℤ}

theorem amount_multiple (h : ∀ i, D ∣ z i) (q : Vec ℤ n) : D ∣ amount z q := by
  by_cases hn : q ≠ 0
  · obtain ⟨i,_,he,_⟩ := amount_spec (z := z) hn
    rw [he]
    rcases le_total 0 (z i) with hi|hi
    · rw [abs_of_nonneg hi]; exact h i
    rw [abs_of_nonpos hi]; exact dvd_neg.mpr (h i)
  simp [amount,hn]

theorem residual_multiple (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0)
    (h : ∀ i, D ∣ z i) (k : ℕ) (i : Fin n) : D ∣ (residual ht hz k).val i := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    rw [residual]
    simp only [advance,after,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact dvd_sub (ih i) (dvd_mul_of_dvd_left (amount_multiple ih _) _)

theorem integral_weights (ht : A.IsTotallyUnimodular) (he : overQ A *ᵥ v.val = 0)
    (hz : v.val = intVec ℚ z) : ∃ a : Vec ℤ n, (weights ht he).val = intVec ℚ a := by
  have hd (i : Fin n) : (factor v : ℤ) ∣ clearVec v i := by
    refine ⟨z i,?_⟩
    have h := congrFun (cleared v) i
    rw [hz,Pi.smul_apply,smul_eq_mul] at h
    simp only [intVec] at h
    exact_mod_cast h
  have hc (i : Fin n) : (factor v : ℤ) ∣ coefficients ht (cleared_null he) i :=
    amount_multiple (residual_multiple ht (cleared_null he) hd i.val) _
  choose a ha using hc
  refine ⟨a,funext fun i ↦ ?_⟩
  change ((coefficients ht (cleared_null he) i : ℤ) : ℚ) / (factor v : ℚ) = (a i : ℚ)
  rw [ha,Int.cast_mul,Int.cast_natCast,mul_comm,mul_div_cancel_right₀ _ (posQ v).ne']

/-- The same output gives an integer expansion if the *values* are integral.
The fractions supplied by the caller and returned by the machine may be unreduced. -/
def IntegralDecodes (A : Mat ℤ m n) (v : Fractions n) (y : Value) :=
  Decodes A v y ∧ ∀ z : Vec ℤ n, v.val = intVec ℚ z →
    ∃ (Q : Mat ℤ n n) (w : Fractions n) (a : Vec ℤ n),
      y = .pair (.integerMatrix Q) (.fractions w) ∧ w.val = intVec ℚ a ∧
      (∑ i, a i • Q i) = z ∧
      ∀ i, (a i = 0 ∧ Q i = 0) ∨
        (0 < a i ∧ Circuits.Circuit (null A) (Q i) ∧ Conforms (realVec (Q i)) (realVec z))

theorem encoded_integral (ht : A.IsTotallyUnimodular) (he : overQ A *ᵥ v.val = 0) :
    IntegralDecodes A v (encoded ht he) := by
  refine ⟨decodes ht he,fun z hz ↦ ?_⟩
  obtain ⟨a,ha⟩ := integral_weights ht he hz
  let h := cleared_null he
  have hp : 0 < (factor v : ℤ) := by exact_mod_cast positive v
  have hw (i : Fin n) : coefficients ht h i = (factor v : ℤ) * a i := by
    have hq : (coefficients ht h i : ℚ) / (factor v : ℚ) = (a i : ℚ) := congrFun ha i
    rw [div_eq_iff (posQ v).ne',mul_comm] at hq
    exact_mod_cast hq
  have hv : clearVec v = (factor v : ℤ) • z := by
    ext i
    have hq := congrFun (cleared v) i
    rw [hz,Pi.smul_apply,smul_eq_mul] at hq
    simp only [intVec] at hq
    exact_mod_cast hq
  refine ⟨directions ht h,weights ht he,a,rfl,ha,?_,fun i ↦ ?_⟩
  · apply smul_right_injective (Vec ℤ n) hp.ne'
    dsimp only
    refine Eq.trans ?_ ((expansion ht h).trans hv)
    rw [Finset.smul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hw,mul_smul]
  rcases terms ht h i with ⟨heq,hq⟩|⟨hpos,hq,hc⟩
  · rw [hw] at heq
    exact .inl ⟨(mul_eq_zero.mp heq).resolve_left hp.ne',hq⟩
  rw [hw] at hpos
  rw [clear_real,hz] at hc
  have hreal : 0 < (factor v : ℝ) := by exact_mod_cast positive v
  exact .inr ⟨pos_of_mul_pos_right hpos hp.le,hq,hc.trans ((Conforms.refl _).scale hreal.le)⟩

theorem timedIntegralDecomposition :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (A : Mat ℤ m n) (v : Fractions n),
      A.IsTotallyUnimodular → overQ A *ᵥ v.val = 0 →
      Runs q d e (m+n) (.pair (.integerMatrix A) (.fractions v)) (IntegralDecodes A v) := by
  let N := fun i : Request ↦ i.m + i.n
  let src := fun i : Request ↦ Value.pair (.integerMatrix i.A) (.fractions i.v)
  have h : Time N (fun i ↦ (src i).words) := by
    have hp : Time N Request.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N Request.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have row := (hn.add hn).add (.const 1)
    have mat := ((hp.mul row).add hp).add (.const 1)
    have cost := (row.add row).add (.const 1)
    simp only [src,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
      Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (mat.add cost).add (.const 1)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have run := encodedAct (A := Request.A) (v := Request.v) a.fst a.snd Request.tu Request.ker
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ IntegralDecodes i.A i.v) run (fun i ↦ encoded_integral i.tu i.ker)
  exact ⟨q,d,e,fun {m n} A v ht he ↦ r ⟨m,n,A,v,ht,he⟩⟩

end GroupOptimization.TrimodularIP.Toolkit

import TrimodularIP.Rounding.CheapStart
import TrimodularIP.Rounding.LogFinal
import TrimodularIP.Rounding.HeightForm
import TrimodularIP.Structure.RayBounds

/-!
# Dyadic batched rounding (lem:dyadic)

A final good batch has a large linear form on its own displacement.
Lemma 8.2 bounds this same form by a constant independent of the list,
yielding a contradiction at the explicit threshold chosen below.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset
open scoped Classical

variable {ι κ τ : Type} {n R : ℕ} {T c ε : ℝ}

namespace Batching

/-- The bound in Lemma 8.2 for b = 2 and a = 3. -/
def formBound (R : ℕ) : ℝ := 100 / 6 * (2 * R + 6 * 3)

theorem formBound_nonneg (R : ℕ) : 0 ≤ formBound R := by unfold formBound; positivity

namespace System

variable [Fintype ι] [Fintype κ] {X : System ι κ n} {s b : Rays n} {w z : Fin n → ℝ}

/-- Apply the form bound to a sub-batch on the final scale. -/
theorem final_form_bound (hI : IntegralWeightBound X.D X.F X.γ R)
    (hno : NoCheapTarget X.D X.F X.γ X.L) (hq : X.q ≤ 2)
    (hcharged : ∀ r, X.H (realVec r) = X.q → Charged X.γ r)
    (ht : 0 < T) (h : X.Stage T (1/T) s w)
    (hb : b ≤ s) (hg : Good X.D X.H X.q b) :
    (b.card : ℝ) ≤ T * formBound R := by
  have hbudget : budget T (1/T) ≤ 1 / 50 := by
    apply budget_small
    rw [mul_one_div, div_self ht.ne']
  have hrows : ∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 2 :=
    fun i ↦ by linarith [h.rows i]
  obtain ⟨he,hu⟩ := weighted_form_bound hI hno hcharged ht hrows h.loss h.ok h.below hb hg
  have hbnd : X.q * b.card / T ≤ formBound R := by
    rw [he]
    unfold formBound
    linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) R)]
  rw [div_le_iff₀ ht, mul_comm _ T] at hbnd
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) X.height).trans hbnd

omit [Fintype κ] in
/-- At a sufficiently large T, the two bounds of the last display
of the proof are incompatible. -/
theorem height_contradiction (hc : 0 < c) (hT : 1 ≤ T) (hq : X.q ≤ 2)
    (hbig : Real.exp (((formBound R + 1) / c)^2) ≤ T)
    (h : X.q * c * Real.sqrt (Real.log T) ≤ 100 / 6 * (X.q * R + 18)) : False := by
  have hlo : formBound R + 1 ≤ Real.sqrt (Real.log T) * c := by
    rw [← div_le_iff₀ hc]
    apply (Real.le_sqrt (div_nonneg (add_nonneg (formBound_nonneg R) zero_le_one) hc.le)
      (Real.log_nonneg hT)).mpr
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbig
  have hh := mul_le_mul_of_nonneg_right X.height
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log T)))
  unfold formBound at hlo
  linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) R)]

/-- A packing attaining the target would give a final good batch larger
than allowed by Lemma 8.2. -/
theorem bound (hc : 0 < c) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hI : IntegralWeightBound X.D X.F X.γ R)
    (hno : NoCheapTarget X.D X.F X.γ X.L) (hq : X.q ≤ 2)
    (hcharged : ∀ r, X.H (realVec r) = X.q → Charged X.γ r)
    (hR : ∀ i, |(stacked X.D X.F *ᵥ z) i| ≤ 1) (hL : X.L z ≤ 2)
    [Fintype τ] {r : τ → Fin n → ℤ} {a : τ → ℝ} (hp : Packing X.D z r a)
    (hr : ∀ i, 0 < a i → Fixed X.D X.I (realVec (r i)) ∧ X.H (realVec (r i)) = X.q) :
    ∀ j : ℕ, target c X.ε (formBound R) ≤ 2^j → ∑ i, a i < (2 : ℝ)^j + 2 / X.ε := by
  intro j hj
  let T := (2 : ℝ)^j
  obtain ⟨hT₀, hN₀, hε₀, hbig₀⟩ :=
    target_bounds (c := c) (B := formBound R) X.threshold_pos
  have hT : 1 ≤ T := hT₀.trans hj
  have ht : 0 < T := zero_lt_one.trans_le hT
  by_contra! hweight
  obtain ⟨k, u, _, hu, _, _⟩ := cheap_start (X := X) hR hL hp hr hT hweight
  obtain ⟨s, v, hlast, _⟩ := reach_last_capped hc hex hT (a := j) rfl k
    (hu.relax (logBudget_nonneg hc _ _))
  obtain ⟨hrows, hsize⟩ := hlast.last_estimates hc ht (hN₀.trans hj) (hε₀.trans hj)
  have hnonempty : 0 < s.card := by
    have hpos : (0 : ℝ) < s.card := by linarith [sq_pos_of_pos ht]
    exact_mod_cast hpos
  obtain ⟨b, hb, _, hmin, hg⟩ := hex s hlast.ok hnonempty
  obtain ⟨hlo,hup⟩ := final_height_estimate hc hI hno hcharged hT hrows hlast.loss
    hlast.ok hlast.below hb hg hsize hmin
  exact height_contradiction hc hT hq (hbig₀.trans hj) (hlo.trans hup)

end System
end Batching

open Batching

theorem InQ3.stacked_le {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
    {z : Fin n → ℝ} (h : InQ3 D F z) : ∀ i, |(stacked D F *ᵥ z) i| ≤ 1 := by
  rintro (i | i)
  · change |(realMat D *ᵥ z) i| ≤ 1
    exact abs_le.mpr ⟨(by linarith [(h.1 i).1]), (h.1 i).2⟩
  · change |(F *ᵥ z) i| ≤ 1
    obtain ⟨hl, hu⟩ := h.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Dyadic batched rounding** (lem:dyadic), using thm:integral through
its absolute bound R. The displayed constant is independent of every
matrix, price, face, and packing. Nonnegativity of H on the whole face and
the upper bound ε ≤ 1 are unnecessary for this proof. -/
theorem dyadicBatchedRounding (R : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
      (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
      (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ),
      MassData D F γ L z → IntegralWeightBound D F γ R →
      ∀ (j : κ) (I : Set ι) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (q : ℝ),
        ((q = 1 ∧ ∀ x, H x = gain F j x) ∨ (q = 2 ∧ ∀ x, H x = -gain F j x)) →
        Extracts D I L H q ε c →
        ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
          Packing D z r w →
          (∀ i, 0 < w i → Fixed D I (realVec (r i)) ∧ H (realVec (r i)) = q) →
          ∑ i, w i ≤ B := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (target c ε (formBound R))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨(2 : ℝ)^a + 2 / ε, ?_⟩
  intro ι κ _ _ n D F γ L z h hI j I H q hsign hex τ _ r w hp hr
  have hq : 1 ≤ q ∧ q ≤ 2 := by
    rcases hsign with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have hrow : ∃ (i : ι ⊕ κ) (a : ℝ), |a| ≤ 3 ∧ ∀ x, H x = a * (stacked D F *ᵥ x) i := by
    rcases hsign with ⟨_, he⟩ | ⟨_, he⟩
    · exact ⟨.inr j, 3, by norm_num, he⟩
    · refine ⟨.inr j, -3, by norm_num, fun x ↦ ?_⟩
      rw [neg_mul]
      exact he x
  have hcharged (u : Fin n → ℤ) (hu : H (realVec u) = q) : Charged γ u := by
    obtain ⟨t, ht⟩ := h.rows.gain_eq u j
    unfold Charged
    rcases hsign with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · rw [he, ht] at hu
      have : γ ⬝ᵥ u + 3 * t = 1 := by exact_mod_cast hu
      omega
    · rw [he, ht] at hu
      have : -(γ ⬝ᵥ u + 3 * t) = 2 := by exact_mod_cast hu
      omega
  let X : Batching.System ι κ n := ⟨D, F, γ, I, L, H, q, ε, h.rows.rounding,
    h.rows.tu, h.price, hq.1, hε, hrow⟩
  exact (Batching.System.bound (X := X) hc hex hI h.excluded hq.2 hcharged
    h.feasible.stacked_le h.loss hp hr a ha.le).le

end GroupOptimization.TrimodularIP

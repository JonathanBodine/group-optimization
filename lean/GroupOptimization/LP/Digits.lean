module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating bounded signed directions with integer weights

For Paper II, Lemma 2.1, we only need to distinguish the changes on
primitive circuit directions. The right-hand sides of the inequalities
never enter the weights.
-/

@[expose] public section

namespace GroupOptimization.LP

open Finset

variable {m B D : ℕ}

def digits (B : ℕ) (v : Fin m → ℤ) : ℤ := ∑ i, (B : ℤ) ^ i.val * v i

theorem digits_lt (hB : m * D < B) (v : Fin m → ℤ)
    (h : ∀ i, (v i).natAbs ≤ D) : |digits B v| < (B : ℤ) ^ m := by
  have hp : 0 < (B : ℤ) := by exact_mod_cast (show 0 < B by omega)
  cases m with
  | zero => simp [digits]
  | succ n =>
    have h1 : (1 : ℤ) ≤ B := by omega
    calc
      _ ≤ ∑ i, |(B : ℤ) ^ i.val * v i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n+1), (B : ℤ) ^ n * D := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _), ← Int.natCast_natAbs]
        exact mul_le_mul (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ i.isLt))
          (Int.ofNat_le.mpr (h i)) (by positivity) (by positivity)
      _ = (B : ℤ) ^ n * (((n + 1) * D : ℕ) : ℤ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring
      _ < (B : ℤ) ^ (n+1) := by
        rw [pow_succ]
        exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hB) (pow_pos hp _)

/-- A positive primary coordinate dominates the remaining coordinates. -/
theorem lead_pos (hB : m * D < B) {z : ℤ} (hz : 0 < z) (v : Fin m → ℤ)
    (h : ∀ i, (v i).natAbs ≤ D) : 0 < (B : ℤ) ^ m * z + digits B v := by
  have hu := (abs_lt.mp (digits_lt hB v h)).1
  have h1 : 1 ≤ z := hz
  have hn := le_mul_of_one_le_right (show 0 ≤ (B : ℤ) ^ m by positivity) h1
  linarith

theorem lead_eq (hB : m * D < B) {z : ℤ} (v : Fin m → ℤ)
    (h : ∀ i, (v i).natAbs ≤ D) (he : (B : ℤ) ^ m * z + digits B v = 0) : z = 0 := by
  rcases lt_trichotomy z 0 with hn | ha | hp
  · have hp := lead_pos hB (neg_pos.mpr hn) (-v) (fun i ↦ by simpa using h i)
    rw [mul_neg, show digits B (-v) = -digits B v by simp [digits, sum_neg_distrib]] at hp
    linarith
  · exact ha
  exact ((lead_pos hB hp v h).ne' he).elim

/-- No admissible nonzero signed vector has zero perturbed price. -/
theorem digits_eq_zero (hB : m * D < B) (v : Fin m → ℤ)
    (h : ∀ i, (v i).natAbs ≤ D) (he : digits B v = 0) : v = 0 := by
  induction m with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ m ih =>
    let u (i : Fin m) := v i.castSucc
    have hu (i : Fin m) : (u i).natAbs ≤ D := h i.castSucc
    have hB' := lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_succ m)) hB
    have eq : digits B u + (B : ℤ) ^ m * v (Fin.last m) = 0 := by
      simpa only [digits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, u] using he
    have hl := lead_eq hB' u hu ((add_comm _ _).trans eq)
    rw [hl, mul_zero, add_zero] at eq
    have hv := ih hB' u hu eq
    exact funext (Fin.lastCases hl (fun i ↦ congrFun hv i))

end GroupOptimization.LP

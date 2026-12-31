import GeneralDeltaIP.FlowMoves.Flip
import GeneralDeltaIP.FiberCost.Results

/-! # Geometric decay for approximate residual optimization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical


variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (c x : Fin m → ℤ)
    (step : (Fin m → ℤ) → Fin m → ℤ)

def path : ℕ → Fin m → ℤ
  | 0 => 0
  | t+1 => step (path t)

theorem path_good (h : ∀ x, good f x → Progress f c x (step x)) (t : ℕ) :
    good f (path step t) := by
  induction t with
  | zero => simp [good,bits,flux,path]
  | succ t ih => exact (h _ ih).feasible

theorem cost_bound (hx : bits x) : |c ⬝ᵥ x| ≤ Gain.norm c := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rcases hx i with h|h <;> simp [h]

private theorem halve {g : ℕ → ℤ} (mono : Antitone g)
    (dec : ∀ j, g j ≤ (m : ℤ) * (g j - g (j+1))) (t : ℕ)
    (pos : 0 < g (t + (m+1))) : 2 * g (t + (m+1)) ≤ g t := by
  let e := t + (m+1)
  have bound (j : ℕ) (hj : t+j ≤ e) :
      (j : ℤ) * g e ≤ m * (g t - g (t+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
      have h := (mono (show t+j ≤ e by omega)).trans (dec (t+j))
      linarith [ih (by omega)]
  have total := bound (m+1) le_rfl
  push_cast at total
  by_contra! bad
  dsimp [e] at *
  linarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m)
    (show g t - 2*g (t+(m+1)) ≤ 0 from by omega)]

theorem path_best (h : ∀ x, good f x → Progress f c x (step x)) (k : ℕ)
    (bound : (2 * (Gain.norm c).natAbs).size ≤ k) (y : Fin m → ℤ) (hy : good f y) :
    c ⬝ᵥ path step ((m+1)*k) ≤ c ⬝ᵥ y := by
  let g (t : ℕ) := c ⬝ᵥ path step t - c ⬝ᵥ y
  have mono : Antitone g := antitone_nat_of_succ_le fun t ↦
    sub_le_sub (h _ (path_good f c step h t)).decrease le_rfl
  have dec (j : ℕ) : g j ≤ (m : ℤ) * (g j - g (j+1)) := by
    unfold g
    rw [sub_sub_sub_cancel_right]
    exact (h _ (path_good f c step h j)).gap _ hy
  have growth (l : ℕ) (pos : 0 < g ((m+1)*l)) :
      (2 : ℤ)^l * g ((m+1)*l) ≤ 2 * Gain.norm c := by
    induction l with
    | zero =>
      simp only [pow_zero,one_mul,Nat.mul_zero,g,path,dotProduct_zero]
      linarith [(abs_le.mp (cost_bound c y hy.1)).1,Gain.norm_nonneg c]
    | succ l ih =>
      rw [Nat.mul_succ] at pos ⊢
      have d := halve mono dec _ pos
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (ih (by omega))
  by_contra! bad
  have pos : 0 < g ((m+1)*k) := sub_pos.mpr bad
  have small : 2 * Gain.norm c < (2 : ℤ)^k := by
    have h : ((2 * (Gain.norm c).natAbs : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast Nat.size_le.mp bound
    simpa [abs_of_nonneg (Gain.norm_nonneg c)] using h
  exact (not_le_of_gt small) ((le_mul_of_one_le_right (by positivity) pos).trans (growth k pos))

theorem compare (y : Fin m → ℤ) (hx : bits x) (hy : bits y) :
    Pricing.weights c ⬝ᵥ x ≤ Pricing.weights c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  have h : (∑ j, |(y - x) j|) < ((m + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin m, (1 : ℤ) := by
        refine sum_le_sum fun j _ ↦ ?_
        have := hx j
        have := hy j
        rw [Pi.sub_apply,abs_le]
        omega
      _ < _ := by simp
  have he := (Pricing.weights_spec c).2 (y - x) h
  rwa [dotProduct_sub, dotProduct_sub, sub_nonneg, sub_nonneg] at he

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

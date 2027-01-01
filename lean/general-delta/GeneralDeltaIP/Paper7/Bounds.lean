import GeneralDeltaChallenges.Paper7Selection
import GeneralDeltaChallenges.HeightErase

/-! # Constants for TU section selection -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Terrain

variable {H H₀ d r c q a base : ℕ} {η : ℝ}

theorem radius_bound (le : H ≤ sectionHeight c) :
    reach H (1 / (4*(d : ℝ))) ≤ sectionRadius d c := by
  have eq : (H : ℝ)/(1/(4*(d : ℝ))) = ((4*d*H : ℕ) : ℝ) := by
    rw [div_div_eq_mul_div]
    push_cast
    ring
  rw [reach,eq,Nat.floor_natCast,sectionRadius]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ le)

theorem room_bound (le : H+1 ≤ H₀) : room H + 1 ≤ 2*(H₀ : ℝ) := by
  have larger : (H : ℝ) + 1 ≤ H₀ := by exact_mod_cast le
  unfold room
  linarith

theorem trial_bound (hd : 0 < d) (ha : 0 < a) (le : H+1 ≤ H₀) :
    (r : ℝ)*(1 + (a : ℝ)*room H) <
      ((1+8*d*H₀*r*a : ℕ) : ℝ) * (1/(4*(d : ℝ))) := by
  have low : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have bound : 1 + (a : ℝ)*room H ≤ (a : ℝ)*(2*(H₀ : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (room_bound le) (Nat.cast_nonneg (α := ℝ) a)
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) r)) ?_
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity : 0 < 4*(d : ℝ))]
  push_cast
  linarith

theorem multiple (hH : 0 < H₀) (hb : 0 < base) (pos : 0 < η)
    (small : η ≤ 1 / ((8*H₀*base^q : ℕ) : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ((m*base^q : ℕ) : ℝ)*η ≤ 1 ∧
      2*(H₀ : ℝ) ≤ ((8*H₀*base^q : ℕ) : ℝ)*η*((m : ℝ)/2) := by
  let x := (base : ℝ)^q*η
  have hx : 0 < x := by unfold x; positivity
  have room : 8*(H₀ : ℝ)*x ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < ((8*H₀*base^q : ℕ) : ℝ))).mp small
    push_cast at h
    unfold x
    linarith
  have h₀ : 1 ≤ (H₀ : ℝ) := by exact_mod_cast hH
  have hx1 : x ≤ 1 := by
    apply le_trans _ room
    exact le_mul_of_one_le_left hx.le (by linarith)
  let m := ⌊1/x⌋₊
  have one : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hx).mpr hx1)
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast one
  have up : (m : ℝ)*x ≤ 1 :=
    (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have down : 1/2 ≤ (m : ℝ)*x := by
    have h : 1 < ((m : ℝ) + 1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
    linarith [mul_le_mul_of_nonneg_right hm hx.le]
  refine ⟨m,one,?_,?_⟩
  · push_cast
    rwa [mul_assoc]
  have lower := mul_le_mul_of_nonneg_left down (Nat.cast_nonneg (α := ℝ) H₀)
  unfold x at lower
  push_cast
  linarith

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

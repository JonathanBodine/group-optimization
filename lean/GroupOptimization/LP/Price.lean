import GroupOptimization.LP.Frame

/-!
# One secondary LP objective

Prioritize the integer primary cost and use the upper-bounded row
readings for successively smaller perturbations. It suffices to
separate changes on primitive circuits.
-/

namespace GroupOptimization.LP

open Circuits Matrix Finset

variable {m n : ℕ}

/-- This is the integral vector actually used for the second solve. -/
def perturb (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) (j : Fin n) : ℤ :=
  (radix A c : ℤ)^m * c j + ∑ i : Fin m, (radix A c : ℤ)^i.val * A i j

def price (B : ℕ) : (Slot m n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (B : ℝ)^m * x mainSlot + ∑ i : Fin m, (B : ℝ)^i.val * x (rowSlot i)
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib]; abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    rw [mul_left_comm _ a, add_right_inj]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

variable (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)

theorem price_apply (B : ℕ) (x : Slot m n → ℝ) :
    price B x = (B : ℝ)^m * x mainSlot +
      ∑ i : Fin m, (B : ℝ)^i.val * x (rowSlot i) := rfl

theorem price_eq (x : Fin n → ℝ) :
    realVec (perturb A c) ⬝ᵥ x = price (radix A c) (lift A c x) := by
  rw [price_apply, lift_main]
  simp only [lift_row, dotProduct, realVec_apply, perturb, Int.cast_add, Int.cast_mul,
    Int.cast_sum, Int.cast_pow, Int.cast_natCast, add_mul, sum_add_distrib, sum_mul,
    Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
  rfl

theorem change (B : ℕ) (g : Slot m n → ℤ) :
    price B (realVec g) = (((B : ℤ)^m * g mainSlot + digits B (fun i ↦ g (rowSlot i)) : ℤ) : ℝ) := by
  simp [price_apply, digits]

theorem primary_le {g : Slot m n → ℤ} (h : Circuit (columns (frame A c)) g)
    (hp : price (radix A c) (realVec g) ≤ 0) : realVec g mainSlot ≤ 0 := by
  rw [change, Int.cast_nonpos] at hp
  rw [realVec_apply, Int.cast_nonpos]
  by_contra! hn
  exact hp.not_gt (lead_pos (Nat.lt_succ_self (m * cap A c)) hn
    (fun i ↦ g (rowSlot i)) (fun i ↦ direction_le A c h _))

theorem rows_eq {g : Slot m n → ℤ} (h : Circuit (columns (frame A c)) g)
    (hp : price (radix A c) (realVec g) = 0) (i : Fin m) : realVec g (rowSlot i) = 0 := by
  rw [change, Int.cast_eq_zero] at hp
  have hb : m * cap A c < radix A c := Nat.lt_succ_self _
  let u (i : Fin m) := g (rowSlot i)
  have hu (j : Fin m) : (u j).natAbs ≤ cap A c := direction_le A c h _
  have hz := lead_eq hb u hu hp
  rw [hz, mul_zero, zero_add] at hp
  exact Int.cast_eq_zero.mpr (congrFun (digits_eq_zero hb u hu hp) i)

end GroupOptimization.LP

import GeneralDeltaChallenges.Paper1Radix
import GeneralDeltaIP.Paper1.Search

/-! # Strict comparisons, positivity, and exact decoding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Matrix Finset

namespace Radix

variable {n Q : ℕ} {x u : Fin n → ℤ}

def tail (Q : ℕ) (x : Fin n → ℤ) : ℤ := ∑ i, (Q : ℤ)^i.val * x i

theorem split (Q : ℕ) (x : Fin (n+1) → ℤ) :
    tail Q x = x 0 + (Q : ℤ) * tail Q (x ∘ Fin.succ) := by
  rw [tail,Fin.sum_univ_succ,tail,mul_sum]
  simp [pow_succ',mul_assoc]

theorem digit_bounds (hq : 0 < Q) (hx : ∀ i, 0 ≤ x i ∧ x i < (Q : ℤ)) :
    0 ≤ tail Q x ∧ tail Q x < (Q : ℤ)^n := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [split,pow_succ']
    have h := ih (x := x ∘ Fin.succ) (fun i ↦ hx i.succ)
    have a := hx 0
    have p : (0 : ℤ) < Q := by exact_mod_cast hq
    refine ⟨add_nonneg a.1 (mul_nonneg p.le h.1),?_⟩
    have e := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h.2) p.le
    rw [mul_add,mul_one] at e
    omega

theorem recover (hq : 0 < Q) (hx : ∀ i, 0 ≤ x i ∧ x i < (Q : ℤ)) (v : ℤ) (j : Fin n) :
    (tail Q x + (Q : ℤ)^n * v) / (Q : ℤ)^j.val % Q = x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have p : (0 : ℤ) < Q := by exact_mod_cast hq
    rw [split,pow_succ',add_assoc,mul_assoc,← mul_add]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (hx 0).1 (hx 0).2]
    | succ j =>
      rw [Fin.val_succ,pow_succ',← Int.ediv_ediv_of_nonneg p.le,Int.add_mul_ediv_left _ _ p.ne',
        Int.ediv_eq_zero_of_lt (hx 0).1 (hx 0).2,zero_add]
      exact ih (x := x ∘ Fin.succ) (fun i ↦ hx i.succ) j

theorem low_le (h : x ∈ Set.Icc 0 u) (c : Fin n → ℤ) : low c u ≤ c ⬝ᵥ x := by
  apply sum_le_sum
  intro j _
  rcases le_total 0 (c j) with hc|hc
  · exact min_le_of_left_le (mul_nonneg hc (h.1 j))
  exact min_le_of_right_le (mul_le_mul_of_nonpos_left (h.2 j) hc)

end Radix

namespace Slice

open Radix

variable {I : Slice} {c x : I.Point}

theorem expand (a : I.radix c) (x : I.Point) :
    I.profit x = 1 + (tail I.J.S x + (I.J.S : ℤ)^I.J.n * (c ⬝ᵥ x - low c I.u)) := by
  rw [profit,a.2.2.1,a.2.2.2]
  simp only [weights,offset,dotProduct,tail,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  ring

theorem digits (a : I.radix c) (h : x ∈ Set.Icc 0 I.u) :
    0 ≤ tail I.J.S x ∧ tail I.J.S x < (I.J.S : ℤ)^I.J.n :=
  digit_bounds (lt_of_lt_of_le (by decide : 0 < 2) a.1) fun j ↦
    ⟨h.1 j,lt_of_le_of_lt (h.2 j) (a.2.1 j)⟩

theorem read_digits (a : I.radix c) (h : x ∈ Set.Icc 0 I.u) (j : Fin I.J.n) :
    digit I.J.S (I.profit x) j.val = x j := by
  rw [digit,expand a,add_sub_cancel_left]
  exact recover (lt_of_lt_of_le (by decide : 0 < 2) a.1)
    (fun j ↦ ⟨h.1 j,lt_of_le_of_lt (h.2 j) (a.2.1 j)⟩) _ j

theorem refine_radix (a : I.radix c) : I.refines c := by
  have p := pow_nonneg (Int.natCast_nonneg I.J.S) I.J.n
  refine ⟨fun x hx ↦ ?_, fun x y hx hy h ↦ ?_, fun x hx y hy h ↦ ?_⟩
  · rw [expand a]
    exact le_add_of_nonneg_right (add_nonneg (digits a hx).1
      (mul_nonneg p (sub_nonneg.mpr (low_le hx c))))
  · have gap := mul_le_mul_of_nonneg_left (show c ⬝ᵥ x - low c I.u + 1 ≤
        c ⬝ᵥ y - low c I.u by omega) p
    rw [mul_add,mul_one] at gap
    rw [expand a,expand a]
    have hx' := (digits a hx).2
    have hy' := (digits a hy).1
    omega
  · funext j
    exact (read_digits a hx j).symm.trans (by rw [h]; exact read_digits a hy j)

theorem decode_radix (a : I.radix c) : I.decodes := by
  intro p x hx e
  have pos : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  rw [Gain.Price.val,div_eq_iff pos.ne',mul_comm] at e
  have z : p.num 0 = p.den * I.profit x := by exact_mod_cast e
  funext j
  rw [readPoint,z,Int.mul_ediv_cancel_left _ p.pos.ne']
  exact read_digits a hx.1 j

end Slice

end GroupOptimization.GeneralDeltaIP.Paper.S1

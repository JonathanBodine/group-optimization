import GeneralDeltaIP.AstraPacking.Frame

/-! # A uniform stock of moves for the common-shift argument -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}

def off (q : ℕ) := (sq q + 1) * q
def reach (q : ℕ) := q * (off q + sq q)
def stock (q : ℕ) := 2 * (sq q + 2 * reach q) + q * (2 * reach q)

theorem sq_le (p : 0 < q) : sq q ≤ off q :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ p)

theorem off_le (p : 0 < q) : off q ≤ reach q :=
  (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p)

def kills (G : Type) [AddCommGroup G] (m : ℕ) := ∀ z : G, (m : ℤ) • z = 0

theorem kills_off : kills G (off (Fintype.card G)) := by
  intro z
  rw [Nat.cast_smul_eq_nsmul, off, mul_smul,card_nsmul_eq_zero,smul_zero]

theorem kills_reach : kills G (reach (Fintype.card G)) := by
  intro z
  rw [Nat.cast_smul_eq_nsmul, reach, mul_smul,card_nsmul_eq_zero]

omit [Fintype G] in
theorem kills.plus {m n : ℕ} (h : kills G m) (k : kills G n) : kills G (m+n) := by
  intro z
  rw [Nat.cast_add,add_smul,h z,k z,add_zero]

omit [Fintype G] in
theorem kills.minus {m n : ℕ} (h : kills G m) (k : kills G n) (le : n ≤ m) :
    kills G (m-n) := by
  intro z
  rw [Nat.cast_sub le,sub_smul,h z,k z,sub_zero]

theorem advance (supply : D.stock A (stock (Fintype.card G)))
    (hx : Box (sq (Fintype.card G)) x) (h : offer A x a)
    (le : m ≤ 2*reach (Fintype.card G)) (kill : kills G m) :
    offer A (D.diag m + x) a := by
  let q := Fintype.card G
  have room : 2*(sq q + m) + q*m ≤ 2*stock q := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))
      (Nat.mul_le_mul_left _ le)
  have h' := extend D.rt supply.1 hx (show 2 * sq q + q*m ≤ 2*stock q by omega) kill h
  have bound : Box (sq q + m) (x + (m : ℤ) • D.t) := by
    intro j
    have tiny : |D.t j| ≤ 1 := D.rt.elim (fun h ↦ by simp [h]) (fun h ↦ h.1 j)
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    apply (abs_add_le _ _).trans
    refine add_le_add (hx j) ?_
    rw [abs_mul,Int.abs_natCast]
    exact mul_le_of_le_one_right (by positivity) tiny
  have h'' := extend D.rs supply.2 bound room kill h'
  rwa [Axes.diag,smul_add,add_comm _ x,← add_assoc]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word

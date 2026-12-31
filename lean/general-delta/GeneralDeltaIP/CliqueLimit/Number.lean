import GeneralDeltaIP.CliqueLimit.Digit

/-! # Two finite obstructions to an arbitrarily long homogeneous chart

Consecutive bordered determinants determine their order. This replaces
the asymptotic distinction between growing and decaying powers.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Limit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {P : Finset ℚ} {x y : ℚ}

theorem unequal (det : StepDet) (hx : digit x 0) (hy : digit y 0)
    (ne : x ≠ y) (nz : x ≠ 0)
    (small : ∀ n ≤ P.card, (stepMatrix (n+1) x y).det ∈ P) : False := by
  have u : digit (x-y) 0 := by simpa using hx.sub hy
  have inj : Injective (fun n : ℕ ↦ x * (x-y)^n) := by
    intro i j eq
    have a := congrArg abs (mul_left_cancel₀ nz eq)
    rw [abs_pow,abs_pow] at a
    exact pow_right_injective₀ (abs_pos.mpr (sub_ne_zero.mpr ne)) u.nonunit a
  have lim := Finset.card_le_card_of_injOn (s := range (P.card+1)) (t := P)
    (fun n ↦ x * (x-y)^n)
    (by intro i hi; change x * (x-y)^i ∈ P; rw [← det]; exact small _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    inj.injOn
  rw [card_range] at lim
  omega

def expr (x y z : ℚ) (n : ℕ) := x^n * (y + (n+1 : ℚ) * z)

theorem successive (x y z : ℚ) (n : ℕ) :
    expr x y z (n+1) - x * expr x y z n = x ^ n * (x*z) := by
  unfold expr
  rw [pow_succ,Nat.cast_succ]
  ring

theorem inject (x y z : ℚ) (hx : x ≠ 0) (hz : z ≠ 0) :
    Injective fun n : ℕ ↦ (expr x y z n,expr x y z (n+1)) := by
  intro i j h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have p : x^i = x^j := by
    apply mul_right_cancel₀ (mul_ne_zero hx hz)
    rw [← successive,← successive,e,f]
  unfold expr at e
  rw [p] at e
  have c := mul_left_cancel₀ (pow_ne_zero j hx) e
  exact Nat.cast_injective (R := ℚ) (add_right_cancel (mul_right_cancel₀ hz
    (add_left_cancel c)))

theorem equal (det : BorderDet) {s u v w d : ℚ} {t : ZMod 2} (hs : digit s t)
    (hu : digit u 1) (hv : digit v 1) (hw : digit w 1) (hd : digit d 0)
    (small : ∀ n ≤ P.card * P.card + 1, (borderMatrix (n+1) s u v w d).det ∈ P) :
    False := by
  have vw := hv.unequal digit.zero
  have wd := hw.unequal hd
  have slope : s*d-u*v ≠ 0 := by
    have e : digit (s*d-u*v) 1 := by
      simpa [show -(1 : ZMod 2) = 1 by decide] using (hs.mul hd).sub (hu.mul hv)
    exact e.unequal digit.zero
  have mem (n) (le : n ≤ P.card * P.card + 1) :
      expr (w-d) (s*(w-d)) (s*d-u*v) n ∈ P := by
    have h := small n le
    rw [det n _ _ _ _ _ vw wd] at h
    exact h
  have lim := Finset.card_le_card_of_injOn (s := range (P.card * P.card + 1))
    (t := P ×ˢ P) _ (by
      intro i hi
      have hi' := mem_range.mp hi
      exact mem_product.mpr ⟨mem i hi'.le,mem (i+1) hi'⟩)
    (inject _ (s*(w-d)) _ (sub_ne_zero.mpr wd) slope).injOn
  rw [card_range,card_product] at lim
  omega

end GroupOptimization.GeneralDeltaIP.Clique.Limit

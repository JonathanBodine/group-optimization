import GeneralDeltaChallenges.Ports

/-!
# Allowed scalar values and paid unit transfers

A paid coordinate can have only one nonzero allowed ternary sign.
Index only these coordinates, so a type replacement always supplies
an allowed sign. Free coordinates need no index at all.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

variable {a c r : ℕ}

/-- The allowable values at an individual matrix column contain zero
and are closed under addition. -/
structure Rules (a : ℕ) where
  ok : Fin a → ℤ → Prop
  zero : ∀ j, ok j 0
  add : ∀ j x y, ok j x → ok j y → ok j (x + y)

namespace Rules

variable {U : Rules a}

def Cost (U : Rules a) (j : Fin a) (x : ℤ) : Prop :=
  |x| ≤ 1 ∧ U.ok j x ∧ ¬ U.ok j (-x)

theorem Cost.ne {j : Fin a} {x : ℤ} (h : U.Cost j x) : x ≠ 0 := by
  rintro rfl
  exact h.2.2 (by rw [neg_zero]; exact h.2.1)

theorem Cost.unique {j : Fin a} {x y : ℤ} (h : U.Cost j x)
    (hy : |y| ≤ 1) (ok : U.ok j y) (ne : y ≠ 0) : y = x := by
  have he : y ≠ -x := fun e ↦ h.2.2 (e ▸ ok)
  have := abs_le.mp h.1
  have := abs_le.mp hy
  have := h.ne
  omega

abbrev Token (U : Rules a) := {j : Fin a // ∃ z, U.Cost j z}

def sign (U : Rules a) (t : U.Token) : ℤ := t.property.choose

theorem cost (U : Rules a) (t : U.Token) : U.Cost t.val (U.sign t) := t.property.choose_spec

/-- A permitted ternary value whose cost, if any, is charged inside S. -/
def Fits (e : Fin c ≃ U.Token) (S : Finset (Fin c)) (j : Fin a) (z : ℤ) : Prop :=
  |z| ≤ 1 ∧ U.ok j z ∧ (¬ U.ok j (-z) → ∃ t ∈ S, (e t).val = j)

/-- The packing family indexed by sets of paid columns. -/
def Admits (A : Matrix (Fin r) (Fin a) ℤ) (e : Fin c ≃ U.Token) (S : Finset (Fin c)) : Prop :=
  ∃ z : Fin a → ℤ, A *ᵥ z = 0 ∧ (∀ j, Fits e S j (z j)) ∧ ∃ j, ¬ U.ok j (-z j)

theorem fits_zero (e : Fin c ≃ U.Token) (S : Finset (Fin c)) (j : Fin a) : Fits e S j 0 :=
  ⟨by simp, U.zero j, fun hn ↦ (hn (by rw [neg_zero]; exact U.zero j)).elim⟩

theorem fits_single {e : Fin c ≃ U.Token} {S : Finset (Fin c)} {j : Fin a} {z : ℤ}
    (h : Fits e S j z) (l : Fin a) : Fits e S l ((Pi.single j z : Fin a → ℤ) l) := by
  by_cases hj : l = j
  · subst l
    simpa using h
  rw [Pi.single_eq_of_ne hj]
  exact fits_zero e S l

end Rules

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

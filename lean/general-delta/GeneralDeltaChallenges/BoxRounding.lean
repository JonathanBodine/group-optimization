import GeneralDeltaChallenges.SignedBox

/-! # Rounding candidates with signed pair bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type} (C : System V) (t : V → ℤ)

def floor (i : V) := t i / 2

def option (i : Literal V) : ℤ := floor t i.1 + if i.2 then 1 else 0

def low (i : Literal V) := act i.2 (option t (i.1,!i.2))

def high (i : Literal V) := act i.2 (option t i)

def accepts (i : Literal V) :=
  let x := option t i
  (i.2 = true → t i.1 % 2 = 1) ∧
  (∀ s, act s x ≤ C.upper (i.1,s)) ∧
  ∀ s j, edge C (i.1,s) j → act s x + low t j ≤ C.bound (i.1,s) j

def bad (i j : Literal V) := edge C i j ∧ C.bound i j < high t i + high t j

def rounding : Clause.System V where
  allowed := accepts C t
  ban := bad C t
  symm := by
    intro i j h
    exact ⟨(signs C).symm h.1, by rw [C.symm j i,add_comm]; exact h.2⟩
  diff := fun h ↦ h.1.1

def choose (b : V → Bool) (i : V) := option t (i,b i)

def Rounding : Prop :=
  ∀ {V : Type} (C : System V) (t : V → ℤ) (b : V → Bool),
    Clause.Fits (rounding C t) b ↔
      holds C (choose t b) ∧ ∀ i, b i = true → t i % 2 = 1

def RetainPacking : Prop :=
  ∀ {V : Type} (C : System V) (t : V → ℤ) (r : ℕ),
    Clause.Packing (signs C) r → Clause.Packing (rounding C t) r

def Near : Prop :=
  ∀ {V : Type} (x t : V → ℤ), (∀ i, |t i - 2 * x i| ≤ 1) →
    ∃ b, choose t b = x ∧ ∀ i, b i = true → t i % 2 = 1

end Box

end GroupOptimization.GeneralDeltaIP.Stable

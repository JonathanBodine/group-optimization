import GeneralDeltaChallenges.ReadingWire

/-! # Constructing a left inverse by propagation from unary readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

variable {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)

def usable (S : Finset (Fin m)) (i : Fin m) (e : Fin N) :=
  i ∉ S ∧ A e i ≠ 0 ∧ ∀ j, j ≠ i → A e j ≠ 0 → j ∈ S

def reached (S : Finset (Fin m)) :=
  S ∪ (univ.filter fun i ↦ ∃ e, usable A S i e)

def grounded := ∀ S : Finset (Fin m), S ≠ univ → ∃ i e, usable A S i e

structure State (m N : ℕ) where
  S : Finset (Fin m)
  R : Matrix (Fin m) (Fin N) ℤ

def State.input (a : State m N) : Value := .pair (.mask a.S) (.integerMatrix a.R)

def first (S : Finset (Fin m)) (i : Fin m) (e : Fin N) :=
  usable A S i e ∧ ∀ f, usable A S i f → e ≤ f

def update (a : State m N) (i : Fin m) (e k : Fin N) : ℤ :=
  A e i * ((if e = k then 1 else 0) - (A * a.R) e k)

def extend (a : State m N) : State m N where
  S := reached A a.S
  R := Matrix.of fun i k ↦ a.R i k +
    ∑ e, if first A a.S i e then update A a i e k else 0

def build : ℕ → State m N
  | 0 => ⟨∅,0⟩
  | r+1 => extend A (build r)

structure Sound (a : State m N) : Prop where
  left : ∀ i ∈ a.S, ∀ j, (a.R * A) i j = (1 : Matrix (Fin m) (Fin m) ℤ) i j
  small : ∀ i e, |a.R i e| ≤ 1
  free : ∀ i ∉ a.S, ∀ e, a.R i e = 0
  used : ∀ i e, a.R i e ≠ 0 → ∀ j, A e j ≠ 0 → j ∈ a.S

def ExtendSound : Prop :=
  ∀ {m N : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
    ∀ a, Sound A a → Sound A (extend A a)

def FromRoots : Prop :=
  ∀ {m N : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (P : Drawing A) (r : ℕ),
    P.wire.Grounded r → grounded A

def Inverse : Prop :=
  ∀ {m N : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) → grounded A →
    (build A m).R * A = 1 ∧ ∀ i j, |(build A m).R i j| ≤ 1

end Reading

end GroupOptimization.GeneralDeltaIP.Gain

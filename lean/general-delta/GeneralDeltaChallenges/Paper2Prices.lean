import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-! # Theorem 2.7(1). The only oracle operation is the final call on the output bits. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Prices

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n B : ℕ}

/-- Time and storage for a rational machine with fixed index and scalar units.
There is no Euclidean division operation on this machine. -/
def Arithmetic (p : Code) (d e s : ℕ) (x : Value) (P : Value → Prop) : Prop :=
  ∃ t y, Exec silent p (.pair (.pair (.idx 1) (.rat 1)) x) t y ∧ t.calls = 0 ∧
    t.time ≤ (s+2)^d ∧ t.bits ≤ (s+x.width+2)^e ∧ P y

def face (S : Set (Fin n → ℝ)) (r : Fin n → ℚ) :=
  {x ∈ S | ∀ y ∈ S, (fun i ↦ (r i : ℝ)) ⬝ᵥ y ≤ (fun i ↦ (r i : ℝ)) ⬝ᵥ x}

def directions (S : Set (Fin n → ℝ)) (B : ℕ) : Prop :=
  ∀ (x : Fin n → ℝ), x ∈ S → ∀ r, x ∉ face S r →
    ∃ g : Fin n → ℤ, (∀ j, |g j| ≤ (B : ℤ)) ∧ 0 < r ⬝ᵥ intVec ℚ g ∧
      ∃ ε : ℝ, 0 < ε ∧ x + ε • intVec ℝ g ∈ S

def binary (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ j, x j = 0 ∨ x j = 1

/-- Signed, self-delimiting little-endian binary, one sign bit per coordinate. -/
def word (u : Fin n → ℤ) : List Bool :=
  (List.ofFn u).flatMap fun a ↦ decide (a < 0) ::
    a.natAbs.bits.foldr (fun b rest ↦ true :: b :: rest) [false]

def optimizer (S : Set (Fin n → ℝ)) (opt : List Bool → Fractions n) : Prop :=
  ∀ z : Fin n → ℤ, (fun j ↦ ((opt (word z)).val j : ℝ)) ∈ face S (intVec ℚ z)

def packet (w : List Bool) := Value.vec w.length fun i ↦ .bit (w.get i)

def input (c : Fractions n) (B : ℕ) :=
  Value.pair (.fractions c) (packet B.bits)

/-- The program precedes a single optimization call. It is independent of S,
uses no direction oracle, and also works with any tie breaking rule. -/
def ShortPrices : Prop :=
  ∃ (p : Code) (d e f : ℕ), ∀ {n B : ℕ}, 1 ≤ n → 1 ≤ B → ∀ c : Fractions n,
    Arithmetic p d e (n+B.size) (input c B) fun out ↦
      ∃ u : Fin n → ℤ, out = packet (word u) ∧ (word u).length ≤ (n+B.size+2)^f ∧
        ∀ S : Set (Fin n → ℝ), directions S B ∨ binary S →
          face S c.val = face S (intVec ℚ u) ∧
          ∀ opt, optimizer S opt → (fun j ↦ ((opt (word u)).val j : ℝ)) ∈ face S c.val

end GroupOptimization.GeneralDeltaIP.Paper.S2.Prices

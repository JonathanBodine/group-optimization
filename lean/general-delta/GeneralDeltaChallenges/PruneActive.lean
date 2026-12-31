import GeneralDeltaChallenges.Relations
import GeneralDeltaChallenges.GridBounds

/-! # An active functional and a shorter triangular lift on a projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

def Identify (U : Space E) (D : Set E) := ∀ z : Bits E, ∃ y ∈ U, Set.EqOn y z D

def Pivot [Fintype E] (A : Matrix (Fin r) E ℤ) (W D : Set E) (x : Bits E)
    (t : Bits (Fin r)) :=
  x ∈ dual (Binary.rowSpace A) ∧ support x ⊆ W ∧ Apart x (cocycle A t) ∧ pairing A x t ≠ 0 ∧
    D ⊆ W ∧ Identify (Binary.rowSpace A) D ∧ Set.EqOn (cocycle A t) 0 D ∧
    ∀ u, Set.EqOn (cocycle A u) 0 D → pairing A x u = 0 → Set.EqOn (cocycle A u) 0 W

def FindPivot : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (U : Space E) (A : Matrix (Fin r) E ℤ),
    Lifts A U → ∀ W : Set E, ¬ Regular (project U W) → ∃ D x t, Pivot A W D x t

def Shorten : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (U : Space E) (A : Matrix (Fin r) E ℤ),
    Lifts A U → ∀ x t, x ∈ dual U → Apart x (cocycle A t) → pairing A x t ≠ 0 →
    ∀ S : Set E, Set.EqOn (cocycle A t) 0 S →
    (∀ y ∈ dual U, support y ⊆ S → pairing A y t = 0) →
    tau (project U S) < maxLength A

def HalfCosts : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Matrix (Fin r) E ℤ) (t : Bits (Fin r))
    (S : Set E), Set.EqOn (cocycle A t) 0 S →
    ∃ z : Bits E, ∀ y ∈ dual (Binary.rowSpace A), support y ⊆ S → pairing A y t = y ⬝ᵥ z

end GroupOptimization.GeneralDeltaIP.Prune

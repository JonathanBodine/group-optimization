import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.Field.Rat

/-! # Combining two reward scales under vertex deletion -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V : Type}

structure Reward [DecidableEq V] (L : Finset (Finset V)) (F : Finset V → ℚ) : Prop where
  empty : ∅ ∈ L
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∪ Y ∈ L
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ Y ∈ L
  zero : F ∅ = 0
  sup : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y)

def Large (L : Finset (Finset V)) (F : Finset V → ℚ) (e : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card < e → ∃ S ∈ L, Disjoint S Z ∧ 0 < F S

def delete [DecidableEq V] (L : Finset (Finset V)) (P : Finset V) :=
  L.filter fun S ↦ Disjoint S P

def charge [DecidableEq V] (F : Finset V → ℚ) (c : ℚ) (S : Finset V) :=
  if S = ∅ then 0 else F S - c

def scaleSize (e u r : ℕ) := (u + 1) * e + 2 * r

/-- The first deletion provides a bounded reward scale. After any small
deletion of the original family, even a multiple of this scale can be charged
while keeping the transversal number above the deletion budget. -/
def ScaleHit : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {L : Finset (Finset V)} {F : Finset V → ℚ}
    {e u r : ℕ}, Reward L F → 0 < e → Large L F (scaleSize e u r) →
    ∃ (Z : Finset V) (M : ℚ), 0 < M ∧ Reward (delete L Z) F ∧ Large (delete L Z) F e ∧
      (∀ S ∈ delete L Z, F S ≤ M) ∧ ∀ P : Finset V, P.card ≤ r →
        Reward (delete L P) (charge F (u*M)) ∧ Large (delete L P) (charge F (u*M)) (r+1)

end GroupOptimization.GeneralDeltaIP.PolyHit

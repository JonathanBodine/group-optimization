import GeneralDeltaChallenges.PairPins
import GeneralDeltaChallenges.SignedBox
import GeneralDeltaChallenges.SortedScore

/-! # A signed site on the doubled grid and its motion reward -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

abbrev Placement (n : ℕ) := Fin 3 → Option (Stable.Clause.Literal (Fin n))

variable {n : ℕ} (A : Placement n)

/-- A missing literal reads the grounded height zero. -/
def place (y : Fin n → ℤ) (j : Fin 3) : ℤ :=
  match A j with
  | none => 0
  | some (i, b) => Stable.Box.act b (y i)

def lower (y : Fin n → ℤ) := layer 2 (place A y) 0
def upper (y : Fin n → ℤ) := layer 2 (place A y) 1

variable (x z : Fin n → ℤ) (P N : Finset (Fin n))

def turn (i : Fin n) : ℤ :=
  z i + ((if i ∈ P then 1 else 0) - (if i ∈ N then 1 else 0)) * (z i - x i)

def push (i : Fin n) : ℤ :=
  x i + (if i ∈ P then 2 else 0) * (z i - x i)

/-- On a descending local coordinate the inward and outward roles swap. -/
def rises (j : Fin 3) : Prop :=
  match A j with
  | none => False
  | some (i, _) => if place A x j ≤ place A z j then i ∈ P else i ∈ N

def layerC (j : Fin 3) : ℤ :=
  if rises A x z P N j then upper A z j else lower A z j

def layerE (j : Fin 3) : ℤ :=
  if rises A x z N P j then lower A z j else upper A z j

def eligible (A : Placement n) (D : (Fin 3 → ℤ) → Prop) (x z : Fin n → ℤ)
    (P N : Finset (Fin n)) : Prop :=
  D (layerC A x z P N) ∧ D (layerE A x z P N)

def reward (A : Placement n) (w : (Fin 3 → ℤ) → ℤ) (x z : Fin n → ℤ)
    (P N : Finset (Fin n)) : ℤ :=
  w (layerC A x z P N) + w (layerE A x z P N) - w (lower A z) - w (upper A z)

def SiteMotion : Prop :=
  ∀ {n : ℕ} (A : Placement n) {D : (Fin 3 → ℤ) → Prop} {w : (Fin 3 → ℤ) → ℤ}
    {x z : Fin n → ℤ},
    (∀ {h r}, D h → D r → D (h ⊓ r) ∧ D (h ⊔ r) ∧ w h + w r ≤ w (h ⊓ r) + w (h ⊔ r)) →
    (∀ i, x i % 2 = 0) → (∀ i, |z i - x i| ≤ 1) →
    D (lower A x) → D (lower A z) → D (upper A z) →
    Stable.Motion.PairReward (eligible A D x z) (reward A w x z) ∧
    ∀ P N, Disjoint P N →
      (eligible A D x z P N ↔ D (lower A (turn x z P N)) ∧ D (upper A (turn x z P N))) ∧
      reward A w x z P N = w (lower A (turn x z P N)) + w (upper A (turn x z P N)) -
        w (lower A z) - w (upper A z) ∧
      (eligible A D x z P N → eligible A D x z ∅ N ∧ D (lower A (push x z P)) ∧
        reward A w x z P N ≤ reward A w x z ∅ N + w (lower A (push x z P)) - w (lower A x))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted

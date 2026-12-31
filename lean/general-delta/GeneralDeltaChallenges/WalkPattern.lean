import GeneralDeltaChallenges.WalkUnit
import GeneralDeltaChallenges.WalkLoss

/-! # Encoding an independent set along a parity-changing walk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type}

def dropSet (D : Finset (Node V × Node V)) (S : Finset V) :=
  D.filter fun e ↦ e.1.1 ∉ S ∧ e.2.1 ∉ S

variable [Fintype V]

def touched (D : Finset (Node V × Node V)) : Finset V :=
  univ.filter fun x ↦ ∃ u v, (u,v) ∈ D ∧ (u.1 = x ∨ v.1 = x)

/-- The bit here records membership, independently of the original
parity bits of the endpoints. A missed arc resets the bit to false. -/
def transitions (D H : Finset (Node V × Node V)) : Finset (Node V × Node V) :=
  univ.filter fun e ↦ ∃ u v, (u,v) ∈ D ∧ u.1 = e.1.1 ∧ v.1 = e.2.1 ∧
    e.2.2 = if (u,v) ∈ H then false else !e.1.2

def pattern (D : Finset (Node V × Node V)) (z : V) (H : Finset (Node V × Node V))
    (b : Bool) : Finset V :=
  (touched D).filter fun x ↦ CanReach (transitions D H) (z,b) (x,true)

def TouchedOdd : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
    {D : Finset (Node V × Node V)}, Thin D (z,false) (z,true) →
    (∀ u v, (u,v) ∈ D → arc G A u v) → touched D ⊆ A ∧ Odd G (touched D)

def DropCount : Prop :=
  ∀ {V : Type} [Fintype V] (D : Finset (Node V × Node V)) (S : Finset V),
    (dropSet D S).card = (misses (pulse D) S).toNat ∧
      ((dropSet D S).card : ℤ) = misses (pulse D) S

def WalkPattern : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
    {D : Finset (Node V × Node V)}, Thin D (z,false) (z,true) →
    (∀ u v, (u,v) ∈ D → arc G A u v) → ∀ S, Independent G S →
      pattern D z (dropSet D S) (decide (z ∈ S)) = S ∩ touched D

end GroupOptimization.GeneralDeltaIP.Stable

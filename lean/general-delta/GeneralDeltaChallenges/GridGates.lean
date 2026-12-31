import GeneralDeltaChallenges.GridThinning
import GeneralDeltaChallenges.GridResponses

/-! # Local equations after pinning coordinates of disjoint circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E T : Type} [Fintype E] [Fintype T]

def Mode (common : Bool) (y : Bits T) : Prop :=
  if common then ∀ i j, y i = y j else ∑ i, y i = 0

/-- An even word supported inside the retained part of a circuit.
No condition is imposed outside this circuit. -/
def Allows (C K : Set E) (x : Bits E) : Prop :=
  response x C = 0 ∧ ∀ i ∈ C \ K, x i = 0

structure Gate (C K : Set E) (N : T → Set E) (p : T → E) (common : Bool) : Prop where
  inside : K ⊆ C
  spot : ∀ i, p i ∈ K
  eval : ∀ x : Bits E, Allows C K x → ∀ i, response x (N i) = x (p i)
  mode : ∀ x : Bits E, Allows C K x → Mode common (x ∘ p)
  realize : ∀ y, Mode common y → ∃ x : Bits E, Allows C K x ∧ ∀ i, x (p i) = y i

def LeftGate : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Set E) (Q : Set T)
    (common : Bool) {k : ℕ} (d : Fin k → T), Uniform C M Q common →
    Injective d → (∀ i, d i ∈ Q) → (∀ i, ProperPart (M (d i)) C) →
    ∃ (K : Set E) (p : Fin k → E), Gate C K (M ∘ d) p common

def RightGate : Prop :=
  ∀ {E : Type} [Fintype E] (C S T : Set E), ProperPart S C → ProperPart T C →
    ∃ K ⊆ C, ∃ x ∈ K, (∀ w : Bits E, Allows C K w → response w S = w x ∧ response w T = w x) ∧
      ∀ b : ZMod 2, ∃ w, Allows C K w ∧ w x = b

def Patching : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (U : Space E) (C K : I → Set E),
    Injective C → Direct U (Set.range C) → ∃ J : Set E,
    (∀ x ∈ center U J, ∀ i, Allows (C i) (K i) x) ∧
    (∀ data : I → Bits E, (∀ i, Allows (C i) (K i) (data i)) →
      ∃ x ∈ center U J, ∀ i, ∀ e ∈ C i, x e = data i e)

end GroupOptimization.GeneralDeltaIP.Grid

import GeneralDeltaChallenges.Paper6Order

/-! # Appendix N. Exact main states and the private chains of the order diagram -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

def height (C : ℕ) := 49*C*depth C
def discarded (C : ℕ) := 16*C+67*C*height C
def fragments (C : ℕ) := C+discarded C
def complexity (C : ℕ) := 2*height C+32*fragments C^2

abbrev Mask (n : ℕ) := Finset (Fin n)

def Depends (B : Finset (Mask n)) (A : Mask n) : Prop :=
  ∀ x y, (∀ b ∈ B, x ∈ b ↔ y ∈ b) → (x ∈ A ↔ y ∈ A)

def Form (basic : Mask n → Prop) (K : ℕ) (A : Mask n) : Prop :=
  ∃ B : Finset (Mask n), B.card ≤ K ∧ (∀ b ∈ B, basic b) ∧ Depends B A

variable (D : GainMultidigraph (Fin n) (Fin e) PUnit) (w : Fin e → ℚ)

def Within (x y : Fin n) (r : ℚ) := ∃ l, Follows D x l y ∧ (l.map w).sum ≤ r

/-- Every finite nonnegative threshold is equivalent to the largest finite
distance included. In particular this is precisely the basic-ball family
defined by Rad in Appendix N. -/
def Basic (A : Mask n) := ∃ (b : Bool) (c : Fin n) (r : ℚ), 0 ≤ r ∧
  ∀ x, x ∈ A ↔ if b then Within D w c x r else Within D w x c r

structure Diagram (n : ℕ) where
  stages : List (Mask n)
  close : Fin n → Mask n

namespace Diagram

variable (P : Diagram n)

def code := Value.pair (.vec P.stages.length fun j ↦ .mask (P.stages.get j)) (.vec n fun x ↦ .mask (P.close x))

def Main (A : Mask n) := A ∈ P.stages

def pieces (A B Y : Mask n) (c : Fin n) : List (Mask n × Fin n) :=
  let Q := (A \ B) ∩ Y
  (if Q = ∅ then [] else [(Q,c)]) ++
    ((A \ (B ∪ Q)).sort (· ≤ ·)).map (fun v ↦ ({v},v))

/-- Private intermediate stage identifiers are a generating quadruple (A,B,Y,c)
and a proper positive prefix length in this list. Main identifiers are masks,
so repetitions of a mask in the enumeration do not duplicate a state. -/
def Chain (A B Y : Mask n) (c : Fin n) :=
  P.Main A ∧ P.Main B ∧ P.Main Y ∧ B ⊂ A ∧ (A \ B) ∩ Y ⊆ P.close c

inductive Emits (P : Diagram n) : Mask n → List (Mask n × Fin n) → Mask n → Prop
  | nil (A) : Emits P A [] A
  | cons {A B Q : Mask n} {c : Fin n} {L} :
      Q ⊆ P.close c → Q ⊆ A → A \ Q ⊂ A →
      Emits P (A \ Q) L B → Emits P A ((Q,c) :: L) B

def Accurate (K : ℕ) :=
  (∀ A, P.Main A ↔ Form (Basic D w) K A) ∧
  (∀ x y, y ∈ P.close x ↔ Within D w x y (1/4) ∧ Within D w y x (1/4)) ∧
  P.Main univ ∧ P.Main ∅ ∧ ∀ A B Y c, P.Chain A B Y c →
    (pieces A B Y c).length ≤ n ∧ P.Emits A (pieces A B Y c) B

end Diagram

def ExactDiagram : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ (q : ICode) (a b : ℕ),
    ∀ {n e : ℕ} (u v : Fin e → Fin n) (w : Fin e → ℚ), 0 ≤ w →
      Runs q a b (n+e) (input u v w) fun out ↦ ∃ P : Diagram n,
        out = P.code ∧ P.Accurate (Flow.Tolls.network u v (labels e)) w (complexity C)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

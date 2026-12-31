import GeneralDeltaChallenges.AngularSeparate
import GeneralDeltaChallenges.CylinderTest

/-! # A rooted cylinder from disjoint paths and nested dual cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def Tube : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    2 ≤ m → ∀ {h k : ℕ} (R : Fin k → Set V),
    Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
    Paths a b p (Set.range y) → (m+3)*(h+1) ≤ k →
    ∃ B : Cylinder.Site m h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
      ∀ i, p i ∈ B (Cylinder.contacts h i)

def Disk : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ {t k : ℕ} (R : Fin k → Set V),
    Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
    Paths a b p (Set.range y) → (m+3)*(t+2) ≤ k → Cylinder.linkedDisk a b p t

end GroupOptimization.GeneralDeltaIP.Angular

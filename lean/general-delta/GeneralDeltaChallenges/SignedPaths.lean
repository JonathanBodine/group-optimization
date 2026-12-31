import GeneralDeltaChallenges.OddPathPacking

/-! # Signed paths with their exact vertex sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

/-- Both bits between a pair are allowed. Loops are immaterial for simple paths. -/
structure Net (V : Type) where
  adj : V → V → ZMod 2 → Prop
  symm : ∀ ⦃x y b⦄, adj x y b → adj y x b
  ne : ∀ ⦃x y b⦄, adj x y b → x ≠ y

variable {V : Type}

abbrev Cost (V : Type) := V → V → ℕ

/-- The last argument records the cost with respect to an arbitrary
directed edge cost function. -/
inductive Trip (G : Net V) (w : Cost V) : V → V → ZMod 2 → Set V → ℕ → Prop
  | nil (x : V) : Trip G w x x 0 {x} 0
  | step {x y z b c S d} (adj : G.adj x y b) (away : x ∉ S)
      (tail : Trip G w y z c S d) : Trip G w x z (b+c) (insert x S) (w x y + d)

def Path (G : Net V) (x y : V) (b : ZMod 2) (S : Set V) := Trip G 0 x y b S 0

def Joined (G : Net V) (B : Set V) (x y : V) := ∃ b S, S ⊆ B ∧ Path G x y b S

def Connected (G : Net V) (B : Set V) := ∀ x ∈ B, ∀ y ∈ B, Joined G B x y

def Odd (G : Net V) (T S : Set V) := ∃ x ∈ T, ∃ y ∈ T, Path G x y 1 S

def Packing : Prop :=
  ∀ {V : Type} [Fintype V] (G : Net V) (T : Set V) (k : ℕ),
    (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j))) ∨
    ∃ H : Set V, H.ncard < 2*k ∧ ∀ S, Odd G T S → ¬ Disjoint S H

def SplitTrip : Prop :=
  ∀ {V : Type} (G : Net V) (w : Cost V) (x y z : V) b S d,
    Trip G w x y b S d → z ∈ S →
    ∃ a c L R l r, Trip G w x z a L l ∧ Trip G w z y c R r ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b ∧ l+r = d

def MergeTrip : Prop :=
  ∀ {V : Type} (G : Net V) (w : Cost V) (x y z : V) b c S T d e,
    Trip G w x y b S d → Trip G w y z c T e → S ∩ T ⊆ {y} →
    Trip G w x z (b+c) (S ∪ T) (d+e)

end GroupOptimization.GeneralDeltaIP.Signed

import GeneralDeltaChallenges.FocusGraph
import GeneralDeltaChallenges.CliqueSpanning

/-! # Graph presentation by minimal tests on a partition into small shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

/-- The direct sum, on the original labels, of the supported sections in all blocks.
We require closure of a word under all selections of blocks, including the full set. -/
def pieces (W : Space E) (p : E → C) : Space E where
  carrier := {x | ∀ B : Set C, (p ⁻¹' B).indicator x ∈ W}
  add_mem' hx hy B := by
    convert W.add_mem (hx B) (hy B) using 1
    ext i
    by_cases h : p i ∈ B <;> simp [h]
  zero_mem' B := by simp
  smul_mem' a x hx B := by
    convert W.smul_mem a (hx B) using 1
    ext i
    by_cases h : p i ∈ B <;> simp [h]

/-- Index the list by the actual elementary words, keeping all repetitions of edge ends. -/
abbrev ListIndex (A : Space E) := {z : Bits E // Pair.Elementary A z}

def tests [Fintype E] (A : Space E) : Bits E →ₗ[ZMod 2] Bits (ListIndex A) :=
  LinearMap.pi fun z ↦ dotProductBilin (ZMod 2) (ZMod 2) z.val

def PieceMembership : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (W : Space E) (p : E → C) (x : Bits E),
    x ∈ pieces W p ↔ ∀ c, (fiber p c).indicator x ∈ W

def CanonicalModel : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (W : Space E) (p : E → C),
    Model (dual W) p →
    let A := dual (pieces W p)
    ∃ (V : Type) (_ : Fintype V) (g : Bits E →ₗ[ZMod 2] Bits V),
      dual W = A ⊓ LinearMap.ker g ∧ Pair.Cells A p g

def TestGraph : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits V),
    Pair.Mapping A g → Clique.Graphical ((dual (A ⊓ LinearMap.ker g)).map (tests A))

def Transport : Prop :=
  ∀ {E : Type} [Fintype E] (U R : Space E) (t a : ℕ) (P : Set E → Prop),
    distance U R ≤ t → Tangle U (2*t+a) P → Tangle R a P

def NearCells : Prop :=
  ∀ {E : Type} [Fintype E] (U R : Space E) (t : ℕ) (P : Set E → Prop),
    Regular R → distance U R ≤ t → Tangle U (2*t+10) P →
    ∃ (W : Space E) (C : Type) (_ : Fintype C) (p : E → C),
      (W = R ∨ W = dual R) ∧ Partition R P 2 p ∧ Partition U P (2*t+2) p ∧ Model (dual W) p

def GraphicList : Prop :=
  ∀ {E : Type} [Fintype E] (U R : Space E) (t : ℕ) (P : Set E → Prop),
    Regular R → distance U R ≤ t → Tangle U (2*t+10) P →
    ∃ (W : Space E) (C : Type) (_ : Fintype C) (p : E → C),
      (W = R ∨ W = dual R) ∧ Partition R P 2 p ∧ Partition U P (2*t+2) p ∧
      Clique.Graphical (W.map (tests (dual (pieces W p))))

end GroupOptimization.GeneralDeltaIP.Focus

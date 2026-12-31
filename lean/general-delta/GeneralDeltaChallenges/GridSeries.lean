import GeneralDeltaChallenges.GridBundle

/-! # Measuring long series classes by their joint rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def copies (V : Space E) (e : E) := {i : E | ∀ x ∈ V, x i = x e}

def thick (V : Space E) (h : ℕ) := {e : E | h ≤ (copies V e).ncard}

/-- The long classes in the dual of every restriction have bounded joint
rank. Including copies of the zero column makes no contribution to rank. -/
def Thin [Fintype E] (U : Space E) (d h : ℕ) : Prop :=
  ∀ D, rk (center (dual U) D) (thick (center (dual U) D) h) ≤ d

def Trim (U : Space E) (d h : ℕ) : Prop :=
  ∀ A S : Set E, Disjoint A S →
    ∃ Y ⊆ S, Y.ncard ≤ h * 2 ^ nullity (center U A) S ∧
      nullity (center U A) S ≤ nullity (center U A) Y + d

def CoordinateCount : Prop :=
  ∀ {E : Type} [Fintype E] (V : Space E) (S : Set E) (h : ℕ),
    (S \ thick V h).ncard ≤ h * 2 ^ rk V S

def ProjectedNullity : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A S : Set E), Disjoint A S →
    nullity (center U A) S = rk (center (dual U) (A ∪ S)ᶜ) S

def Trimming : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (d h : ℕ), Thin U d h → Trim U d h

def LongBundle : Prop :=
  ∀ n l : ℕ, 4 ≤ n → 1 ≤ l → ∃ d : ℕ, 1 ≤ d ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (h : ℕ), 1 ≤ h →
      OmitBoth n U → ¬ Thin U d h →
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle U P ∧ ∀ C ∈ P, h ≤ C.ncard

end GroupOptimization.GeneralDeltaIP.Grid

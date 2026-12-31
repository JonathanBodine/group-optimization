import GeneralDeltaChallenges.GridConnect

/-! # Two lists of demands with a common family of physical columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def Spans (U : Space E) (P : Set E) := rk U P = finrank (ZMod 2) U

def cost (U : Space E) (P S T D : Set E) := rk U (S ∪ D) + rk U (T ∪ (P \ D))

def Lower (U : Space E) (P S T : Set E) (m : ℕ) :=
  ∀ D ⊆ P, finrank (ZMod 2) U + m ≤ cost U P S T D

def Tight (U : Space E) (P S T : Set E) (m : ℕ) (D : Set E) :=
  D ⊆ P ∧ cost U P S T D = finrank (ZMod 2) U + m

def MinimumOrder (U : Space E) (P S T : Set E) (m : ℕ) :=
  Lower U P S T m ∧ ∃ D, Tight U P S T m D

def Shows (U : Space E) (P S T : Set E) (m : ℕ) (H : Set E) :=
  H ⊆ P ∧ rk U H = H.ncard ∧ rk U H + m = finrank (ZMod 2) U ∧
    Spans U (S ∪ H) ∧ Spans U (T ∪ H)

def ExactOrder : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E),
    Spans U (P ∪ S) → Spans U (P ∪ T) → ∃ m, MinimumOrder U P S T m

def Expose : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E) (m : ℕ),
    Spans U (P ∪ S) → Spans U (P ∪ T) → MinimumOrder U P S T m →
      ∃ H, Shows U P S T m H

def Converse : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
    Shows U P S T m H → Lower U P S T m

def Witnesses : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
    Shows U P S T m H →
      ∃ A ⊆ S, ∃ B ⊆ T, A.ncard = m ∧ B.ncard = m ∧ Shows U P A B m H

def Kernel : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
    Shows U P S T m H →
      finrank (ZMod 2) (center U H) = m ∧ Spans (center U H) S ∧ Spans (center U H) T

end GroupOptimization.GeneralDeltaIP.TableCut

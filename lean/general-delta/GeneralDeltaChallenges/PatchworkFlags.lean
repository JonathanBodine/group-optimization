import GeneralDeltaChallenges.Flags
import GeneralDeltaChallenges.TableParts

/-! # Simultaneous regularity for a member of a disjoint family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag

variable {E I : Type} {U : Space E} {n k : ℕ} {S : I → Set E}

def IndependentProjections (U : Space E) (S : I → Set E) :=
  ∀ i x, x ∈ U → ∃ y ∈ U, ∀ j, ∀ e ∈ S j, y e = (S i).indicator x e

def IndependentSections (U : Space E) (S : I → Set E) :=
  ∀ i x, x ∈ U → (∀ e, e ∉ ⋃ j, S j → x e = 0) → (S i).indicator x ∈ U

def Both (U : Space E) (S : Set E) :=
  Regular (project U S) ∧ Regular (sectionSpace U S)

def Selection : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (S : Fin n → Set E),
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    IndependentProjections U S → IndependentSections U S →
    2 * nonregularity U < n → ∃ i, Both U (S i)

end GroupOptimization.GeneralDeltaIP.Patchwork

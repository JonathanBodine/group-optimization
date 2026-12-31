import GeneralDeltaChallenges.Flaps

/-! # Pin tests for the two-input replacement of a flap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

def Distinct : Prop :=
  ∀ {E C V : Type} (D : Pieces E C V) (c : C),
    ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
    pair D c x y ≠ 0 ∧
      ∀ u ∈ D.nodes c, ∀ v ∈ D.nodes c, u ≠ v →
        (pair D c x y = pair D c u v ↔ ({x,y} : Set V) = {u,v})

def Detect : Prop :=
  ∀ {E C V : Type} (D : Pieces E C V), Joined D →
    ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
      Detected (display D) (D.tag ⁻¹' {c}) (pair D c x y)

def Only : Prop :=
  ∀ {E C V : Type} (D : Pieces E C V) (c : C) (g : Form (Port D)),
    Detected (display D) (D.tag ⁻¹' {c}) g →
    ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ pair D c x y = g

end GroupOptimization.GeneralDeltaIP.Flaps

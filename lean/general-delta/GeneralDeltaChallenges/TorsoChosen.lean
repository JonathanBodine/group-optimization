import GeneralDeltaChallenges.TorsoLift
import GeneralDeltaChallenges.FlapsScene

/-! # Whole components incident with a chosen set of retained vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

abbrev Selected (a b : E → V) (H : Set E) (A Z U : Set V) :=
  {T // Region a b H A Z T ∧ (fringe a b H Z T ∩ U).Nonempty}

def chosen (a b : E → V) (H : Set E) (A Z U : Set V) :=
  {e ∈ H | ∃ T : Selected a b H A Z U, a e ∈ T.val ∨ b e ∈ T.val}

def boundary (a b : E → V) (H : Set E) (A Z U : Set V)
    (T : Selected a b H A Z U) := fringe a b H Z T.val

def mark (G : Scene E V) (H : Set E) :=
  G.rim ∪ vertices G.a G.b (G.graph \ H)

def Clean (G : Scene E V) (H : Set E) (A Z U : Set V) :=
  Disjoint U (mark G H) ∧
    ∀ T : Selected G.a G.b H A Z U, Disjoint T.val (mark G H)

structure Localized (a b : E → V) (H : Set E) (A Z U : Set V)
    (t : chosen a b H A Z U → Selected a b H A Z U) : Prop where
  exact : ∀ (e : chosen a b H A Z U) (T : Selected a b H A Z U),
    t e = T ↔ a e ∈ T.val ∨ b e ∈ T.val
  ends : ∀ e, let T := t e
              a e ∈ boundary a b H A Z U T ∪ T.val ∧ b e ∈ boundary a b H A Z U T ∪ T.val

def Allocate : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z U : Set V), vertices a b H ⊆ A →
    ∃ t, Localized a b H A Z U t

def Join : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z U : Set V)
    (t : chosen a b H A Z U → Selected a b H A Z U), Localized a b H A Z U t →
    ∀ T, ∀ x ∈ boundary a b H A Z U T, ∀ y ∈ boundary a b H A Z U T,
      Tied (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) (insert x (insert y T.val))

def Install : Prop :=
  ∀ {E V : Type} (G : Scene E V) (H : Set E) (A Z U : Set V),
    H ⊆ G.graph → vertices G.a G.b H ⊆ A → Small G.a G.b H A Z →
    Clean G H A Z U →
    let S := chosen G.a G.b H A Z U
    let C := Selected G.a G.b H A Z U
    ∃ D : Flaps.Pieces S C V, D.nodes = boundary G.a G.b H A Z U ∧
      Flaps.Installed G S D Subtype.val ∧ Flaps.Joined D

end GroupOptimization.GeneralDeltaIP.Torso

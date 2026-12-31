import GeneralDeltaChallenges.TrackMesh

/-! # Contracting an arbitrary subdivision to a prescribed step on each path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {D : E → ℕ} {c : (i : E) → Fin (D i + 1)}

def pull (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) :
    Nodes V D → V :=
  Sum.elim id fun t ↦ if t.2.val < (c t.1).val then a t.1 else z t.1

def Collapse (a z : E → V) (l r : I → W) (p : V → W) :=
  Surjective p ∧ (∀ w, Tied a z (p ⁻¹' {w})) ∧
    ∀ i, Bridge a z (p ⁻¹' {l i}) (p ⁻¹' {r i})

def Pull : Prop :=
  ∀ {V E : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)),
    Collapse (source a D) (target z D) a z (pull a z D c)

def LiftParts : Prop :=
  ∀ {V E W I : Type} (a z : E → V) (l r : I → W) (p : V → W),
    Collapse a z l r p →
      (∀ S : Set W, Tied l r S → Tied a z (p ⁻¹' S)) ∧
      (∀ S T : Set W, Bridge l r S T → Bridge a z (p ⁻¹' S) (p ⁻¹' T))

def LiftMesh : Prop :=
  ∀ {V E W I : Type} (a z : E → V) (l r : I → W) (p : V → W)
    (m n : ℕ) (X Y : W → ℕ), Collapse a z l r p → Mesh l r m n X Y →
      Mesh a z m n (X ∘ p) (Y ∘ p)

end GroupOptimization.GeneralDeltaIP.Tracks

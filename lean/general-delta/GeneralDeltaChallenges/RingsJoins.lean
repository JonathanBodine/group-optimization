import GeneralDeltaChallenges.RingsAcross
import GeneralDeltaChallenges.TerraceJoins

/-! # Uniform disk repair and pair joins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

open Block PairRepair Exterior ReturnTest GroupOptimization.GeneralDeltaIP.Flag

def Placed [Fintype E] (W : Space E) (S : Set E) (N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (d m n l : ℕ) (G : Scene E V) (p : Fin (m+1) → V)
    (u : Fin (d+1) → V) (D : Set V) (f : V → ℕ),
    W = total G ∧ Divide G S p D ∧ DiskOrder G.a G.b S p ∧
    Layers G S u p f n l ∧ N ≤ n ∧ n + N ≤ l

def scale (s w t : ℕ) := max ((2*s+1)*(2*w+2)+1) (span w (pad w t))

def Site : Prop :=
  ∀ {E : Type} [Fintype E] {N : ℕ} (W : Space E) (S : Set E) (s w t : ℕ),
    Placed W S N → scale s w t ≤ N → Geometric W S t s w

def Test : Prop :=
  ∀ s : ℕ, ∃ w : ℕ, ∀ {E : Type} [Fintype E] {k m e t : ℕ},
    Prices k e t → ∀ T : Relations.Rel E (Fin (m+1)),
    strips T (fun A B P ↦ ringCut T A B P k t) s w → diskTests T s s e

def Uniform : Prop :=
  ∀ k : ℕ, ∃ N b : ℕ, ∀ {E V : Type} [Fintype E] [Fintype V]
    {d m n l : ℕ} (G : Scene E V) (S : Set E)
    (u : Fin (d+1) → V) (p : Fin (m+1) → V) (D : Set V) (f : V → ℕ),
    Divide G S p D → Layers G S u p f n l → N ≤ n → n + N ≤ l →
    nonregularity (total G) ≤ k → within (shore G S p) b

def Joins : Prop :=
  ∀ k : ℕ, ∃ N b : ℕ, ∀ {E : Type} [Fintype E] (W : Space E) (S : Set E),
    Placed W S N → nonregularity W ≤ k →
      ∃ Z, Pair.Join Z S ∧ (distance (dual W) Z ≤ b ∨ distance W Z ≤ b)

end GroupOptimization.GeneralDeltaIP.Rings

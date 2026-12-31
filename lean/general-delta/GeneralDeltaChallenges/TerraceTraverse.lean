import GeneralDeltaChallenges.TerraceMove

/-! # The induced levels still visible in a cleared strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def Clear : Prop :=
  ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
    (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) (i j : ℕ) (P : Set E) (c : V → V),
    let A := horizontal G S H f i j
    let B := vertical G S H f i j
    let X := band (c '' U) f i j
    let L := induced (c ∘ G.a) (c ∘ G.b) (H \ discarded A B P) X
    Levels G S p H U f o t R → 0 < i → j < n → Move G H f n c (discarded A B P) →
    Strict (reroute G c) S p A B P (Subtype.val : L → E) X

def Traverse : Prop :=
  ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
    (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (i j w : ℕ)
    (P : Set E) (c : V → V),
    let A := horizontal G S H f i j
    let B := vertical G S H f i j
    Levels G S p H U f o t R → 0 < i → i ≤ j → j < n → 2*w+2 ≤ j+1-i →
    Collapse G (A ∩ P) c → thin (reroute G c) S p A B P w →
    Scenery.Fan (reroute G c) S p A B P

def Fanned : Prop :=
  ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
    (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (s w : ℕ),
    Levels G S p H U f o t R → (2*s+1)*(2*w+2) < n → Scenery.Fanned G S p s w

end GroupOptimization.GeneralDeltaIP.Terrace

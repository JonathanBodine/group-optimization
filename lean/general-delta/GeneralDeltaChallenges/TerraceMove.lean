import GeneralDeltaChallenges.TerraceWindow

/-! # The part of a levels presentation that must survive the strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Levels (G : Scene E V) (S : Set E) (p : M → V) (H : Set E) (U : Set V)
    (f : V → ℕ) (o : V) {n : ℕ} (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) : Prop where
  net : Network G H U f o t R
  margin : Margin G S p ∅ H U f o n
  deep : ∀ e ∈ S, 3*n ≤ f (G.a e) ∧ 3*n ≤ f (G.b e)
  paths : Traffic G.a G.b (induced G.a G.b H {x | 2*n ≤ f x}) U f (Set.range t) n

structure Move (G : Scene E V) (H : Set E) (f : V → ℕ) (n : ℕ) (c : V → V)
    (Z : Set E) : Prop where
  level : ∀ x, f (c x) = f x
  high : ∀ x, n ≤ f x → c x = x
  dropped : ∀ e ∈ Z, f (G.a e) < n ∨ f (G.b e) < n
  same : ∀ e ∈ H, f (G.a e) = f (G.b e) → e ∈ Z → c (G.a e) = c (G.b e)

def MoveStrip : Prop :=
  ∀ {E V : Type} (G : Scene E V) (S H : Set E) (f : V → ℕ) (n i j : ℕ)
    (c : V → V) (P : Set E),
    let A := horizontal G S H f i j
    let B := vertical G S H f i j
    j < n → Collapse G (A ∩ P) c → Move G H f n c (discarded A B P)

def MoveRows : Prop :=
  ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ) (n : ℕ)
    (c : V → V) (Z : Set E), Move G H f n c Z →
    Route G.a G.b H U f → Rows G.a G.b H U f (3*n) →
    Route (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f ∧
    Rows (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f (3*n)

def MoveRoots : Prop :=
  ∀ {E V : Type} {n : ℕ} (G : Scene E V) (H : Set E) (f : V → ℕ)
    (o : V) (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V)
    (c : V → V) (Z : Set E), Move G H f n c Z →
    Roots G H f o t R → Roots (reroute G c) (H \ Z) f o t R

def MovePaths : Prop :=
  ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y : Set V) (n : ℕ) (c : V → V) (Z : Set E), Move G H f n c Z →
    Traffic G.a G.b (induced G.a G.b H {x | 2*n ≤ f x}) U f Y n →
    Traffic (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f Y n

def MoveAll : Prop :=
  ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
    (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) (c : V → V) (Z : Set E),
    Levels G S p H U f o t R → Move G H f n c Z → (∀ v ∈ G.rim, c v = v) →
    Network (reroute G c) (H \ Z) (c '' U) f o t R ∧
    Margin (reroute G c) S p Z (H \ Z) (c '' U) f o n

end GroupOptimization.GeneralDeltaIP.Terrace

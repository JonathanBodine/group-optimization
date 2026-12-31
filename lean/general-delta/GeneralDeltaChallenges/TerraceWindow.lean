import GeneralDeltaChallenges.TerraceMargin

/-! # Choosing a consecutive strip missed by the observations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def active (f : V → ℕ) (i j : ℕ) := {x | i ≤ f x ∧ f x ≤ j}

def touches (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  {e | e ∈ G.graph \ S ∧ (G.a e ∈ active f i j ∨ G.b e ∈ active f i j)}

def across (G : Scene E V) (H : Set E) (f : V → ℕ) :=
  {e | e ∈ H ∧ f (G.a e) = f (G.b e)}

def horizontal (G : Scene E V) (S H : Set E) (f : V → ℕ) (i j : ℕ) :=
  touches G S f i j ∩ across G H f

def vertical (G : Scene E V) (S H : Set E) (f : V → ℕ) (i j : ℕ) :=
  touches G S f i j \ across G H f

def ClearBand : Prop :=
  ∀ {E V : Type} [Fintype E] (G : Scene E V) (S : Set E) (f : V → ℕ)
    (Q : Set E) (s n w : ℕ), Q.ncard ≤ s → (2*s+1)*(2*w+2) < n →
      ∃ i j, 0 < i ∧ i ≤ j ∧ j < n ∧ 2*w+2 ≤ j+1-i ∧
        Disjoint Q (touches G S f i j)

def Window : Prop :=
  ∀ {E V M : Type} (G : Scene E V) (S H : Set E) (p : M → V) (U : Set V)
    (f : V → ℕ) (o : V) (i j n : ℕ), Margin G S p ∅ H U f o n →
    3*n ≤ f o → 0 < i → j < n →
    let A := horizontal G S H f i j
    let B := vertical G S H f i j
    Scenery.Window G S p A B ∧ Disjoint A B ∧ A ∪ B = touches G S f i j

end GroupOptimization.GeneralDeltaIP.Terrace

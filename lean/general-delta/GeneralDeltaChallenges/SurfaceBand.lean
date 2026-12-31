import GeneralDeltaChallenges.SurfaceShrink

/-! # Finite annular presentations and independent contraction sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def Band [Fintype E] (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (C : Set (Set E)) :=
  ∃ (F : Type) (_ : Fintype F) (c d : E → F) (q : Fin (m+1) → F) (r : Fin (n+1) → F),
    MapData a b H p y c d q r ∧ ∀ L ∈ C, Seam c d H q r L

def Forest : Prop :=
  ∀ {E V : Type} [Fintype E] (a b : E → V) (P S : Set E) (g : V → V),
    Identify a b P g → S ⊆ P → independent a b S →
    ∃ A ⊆ P, S ⊆ A ∧ Identify a b A g ∧ independent a b A

def Change : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b a' b' : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)},
    Band a b H p y C → (∀ e ∈ H, a e = a' e ∧ b e = b' e) →
    Band a' b' H p y C

def Minor : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
    ∀ {K P S : Set E} {g : V → V}, K ⊆ H → P ⊆ H → Disjoint K P →
    Identify a b P g → separate g p y → S ⊆ P → independent a b S →
    (∀ A ∈ C, A ∩ H ⊆ K ∪ S) →
    Band (g ∘ a) (g ∘ b) K (g ∘ p) (g ∘ y) C

def Discard : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
    ∀ {k : ℕ} (j : Fin (k+1) ↪o Fin (m+1)), clear a b H p y j →
      Band a b H (p ∘ j) y C

end GroupOptimization.GeneralDeltaIP.Surface

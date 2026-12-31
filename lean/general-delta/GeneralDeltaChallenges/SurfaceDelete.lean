import GeneralDeltaChallenges.Surface

/-! # Collapsing the faces along the deleted labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

structure Identify (a b : E → V) (P : Set E) (g : V → V) : Prop where
  pin : ∀ e ∈ P, g (a e) = g (b e)
  preserve : ∀ x : Bits V, (∀ e ∈ P, x (a e) = x (b e)) → x ∘ g = x

def Representatives : Prop :=
  ∀ {E V : Type} (a b : E → V) (P : Set E), ∃ g, Identify a b P g

def Factors : Prop :=
  ∀ {E V : Type} {a b : E → V} {P : Set E} {g : V → V}, Identify a b P g →
    ∀ {I : Type} (f : V → I), (∀ e ∈ P, f (a e) = f (b e)) → f ∘ g = f

def Delete : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
    ∀ {L : Set E} {g : F → F}, L ⊆ H → Identify c d (H \ L) g →
    MapData a b L p y (g ∘ c) (g ∘ d) (g ∘ q) (g ∘ r)

def SeamDelete : Prop :=
  ∀ {E I J F : Type} {H L S : Set E} {c d : E → F} {q : I → F} {r : J → F}
    {g : F → F}, L ⊆ H → Identify c d (H \ L) g →
    Seam c d H q r S → S ∩ H ⊆ L → Seam (g ∘ c) (g ∘ d) L (g ∘ q) (g ∘ r) S

end GroupOptimization.GeneralDeltaIP.Surface

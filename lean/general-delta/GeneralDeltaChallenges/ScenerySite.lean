import GeneralDeltaChallenges.SceneryCuts

/-! # Graph conditions for reaching a fan or an annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def thin (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (w : ℕ) :=
  ∀ {I : Type} [Fintype I] (j : I → E) (X Y Z : Set V) (L : Set (Set V)),
    Strict G S p A B P j X → layers (G.a ∘ j) (G.b ∘ j) Y Z L →
    2*w+2 ≤ L.ncard → separated (G.a ∘ j) (G.b ∘ j) Y Z w

def windows (G : Scene E V) (S : Set E) (p : M → V)
    (C : Scene E V → Set E → Set E → Set E → Prop) (s w : ℕ) :=
  ∀ Q : Set E, Q.ncard ≤ s →
    ∃ A B : Set E, Window G S p A B ∧ Disjoint A B ∧ Disjoint Q (A ∪ B) ∧
      ∀ P ⊆ A ∪ B, ∀ c : V → V, Collapse G (A ∩ P) c →
        thin (reroute G c) S p A B P w → C (reroute G c) A B P

def Fanned (G : Scene E V) (S : Set E) (p : M → V) (s w : ℕ) :=
  windows G S p (fun H ↦ Fan H S p) s w

def Ringed [Fintype E] [Fintype V] (G : Scene E V) (S : Set E) (p : Fin (n+1) → V)
    (m s w : ℕ) :=
  windows G S p (fun H A B P ↦ Ring H S p A B P m) s w

def Thin : Prop :=
  ∀ {E V M N : Type} [Fintype V] (G : Scene E V) (S : Set E) (p : M → V)
    (v : M → N) (D A B P : Set E) (c : V → V) (w : ℕ), Window G S p A B →
    Collapse G (A ∩ P) c → narrow (restrictTo v (shore G S p)) D A B P w →
    thin (reroute G c) S p A B P w

def ApplyWindows : Prop :=
  ∀ {E V M : Type} [Fintype V] (G : Scene E V) (S : Set E) (p : M → V)
    (C : Scene E V → Set E → Set E → Set E → Prop)
    (L : Set E → Set E → Set E → Prop) (s w : ℕ),
    windows G S p C s w →
    (∀ A B P c, Window G S p A B → Collapse G (A ∩ P) c →
      C (reroute G c) A B P → L A B P) → strips (shore G S p) L s w

def Site : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n m s w : ℕ}
    (G : Scene E V) (S : Set E) (p : Fin (n+1) → V) (D : Set V),
    Divide G S p D →
    (Fanned G S p s w ∨ (DiskOrder G.a G.b S p ∧ Ringed G S p m s w)) →
    Geometric (total G) S m s w

end GroupOptimization.GeneralDeltaIP.Scenery

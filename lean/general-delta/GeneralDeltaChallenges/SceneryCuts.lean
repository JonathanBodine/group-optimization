import GeneralDeltaChallenges.SceneryFrontier

/-! # Testing the unspecialized space after the strip moves -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag

def Before : Prop :=
  ∀ {E V F I M N : Type} [Fintype E] [Fintype F] [Fintype I]
    (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V)
    (D : Set V) (q : N → V) (u : F → E) (i : I → E),
    Window G S p A B → Collapse G (A ∩ P) c →
    Far (reroute G c) S D q u → Near (reroute G c) D i →
      graphTest (exposed (reroute G c) S q u) (c ∘ G.a ∘ i) (c ∘ G.b ∘ i) q
        (nonregularity (total G))

def Fan (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) :=
  ∃ (N : Type) (_ : Fintype N) (D : Set V) (q : N → V) (R : Set E),
    Frontier G S p A B P D q R ∧ (Fintype.card N ≤ 1 ∨
    ∃ (I : Type) (_ : Fintype I) (i : I → E),
      Near G D i ∧ linkedFan (G.a ∘ i) (G.b ∘ i) q)

def Ring [Fintype E] [Fintype V] (G : Scene E V) (S : Set E) (p : Fin (n+1) → V)
    (A B P : Set E) (m : ℕ) :=
  Fan G S p A B P ∨
  ∃ (d : ℕ) (D : Set V) (q : Fin (d+1) → V) (R : Set E),
    Frontier G S p A B P D q R ∧
    Annulus (G.a ∘ (Subtype.val : R → E)) (G.b ∘ Subtype.val) (Sum.elim q p) ∧
    ∃ (I : Type) (_ : Fintype I) (i : I → E),
      Near G D i ∧ linkedDisk (G.a ∘ i) (G.b ∘ i) q m

def FanCut : Prop :=
  ∀ {E V M : Type} [Fintype E] [Fintype V]
    (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V),
    Window G S p A B → Collapse G (A ∩ P) c → Fan (reroute G c) S p A B P →
    fanCut (shore G S p) A B P (nonregularity (total G))

def RingCut : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n m : ℕ}
    (G : Scene E V) (S : Set E) (p : Fin (n+1) → V) (A B P : Set E) (c : V → V),
    Window G S p A B → Collapse G (A ∩ P) c → Ring (reroute G c) S p A B P m →
    ringCut (shore G S p) A B P (nonregularity (total G)) m

end GroupOptimization.GeneralDeltaIP.Scenery

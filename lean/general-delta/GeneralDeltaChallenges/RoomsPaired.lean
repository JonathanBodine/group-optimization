import GeneralDeltaChallenges.RoomsFour

/-! # A single array in the original graph and on the retained vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def double (P : ℕ → ℕ → Set V) (i j : ℕ) := block P (2*i+1) (2*j+1)

def view (P : ℕ → ℕ → Set V) (Z : Set V) (i j : ℕ) := P i j ∩ Z

def Double : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ k, 2*k+3 ≤ n → Layout a b H (double P) k

def Project : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ A Z, area P n ⊆ A →
    (∀ i j, i ≤ n → j ≤ n → (P i j ∩ Z).Nonempty) →
    Layout Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z) n

structure Paired (G : Scene E V) (o : V) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ) : Prop where
  old : Layout G.a G.b (Torso.ordinary G o) P k
  inside : area P k ⊆ {o}ᶜ
  dis : Disjoint (area P k) G.rim
  new : Layout Prod.fst Prod.snd
    (Torso.roads G.a G.b (Torso.ordinary G o) {o}ᶜ Z) (view P Z) k

def Prepare : Prop :=
  ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
    {W : Drawing G.a G.b (Torso.ordinary G o) h} {p : Fin 4 → V} {Z : Set V},
    Torso.CompassData G o h W p → Torso.Core G o p Z →
    ∀ k, 2*k+4 ≤ h → Paired G o Z (double (raw W)) k

end GroupOptimization.GeneralDeltaIP.Rooms

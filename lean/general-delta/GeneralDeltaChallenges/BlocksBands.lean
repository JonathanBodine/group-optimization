import GeneralDeltaChallenges.Blocks

/-! # A concentric family of separators around the top contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

def low (L : Set V) (P : ℕ → ℕ → Set V) (r k : ℕ) :=
  L ∪ rect P 0 0 r k

def guard (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  border P (k+i) (k+i) (r-i) (r-i)

def core (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  middle P (k+i) (k+i) (r-i) (r-i)

def rest (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  outer P r (k+i) (k+i) (r-i) (r-i)

def Bands : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {k l}, k+2*l+2 ≤ r →
    ∀ i, 0 < i → i ≤ l →
    Fits r (k+i) (k+i) (r-i) (r-i) ∧
    guard P r k i ⊆ area P r ∧ (guard P r k i).Nonempty ∧
    Tied G.a G.b (Torso.ordinary G o) (guard P r k i) ∧
    Fences.seeds (low L P r k) (guard P r k) i ⊆ L ∪ rest P r k i ∧
    core P r k l ⊆ core P r k i ∧
    ∀ j, i < j → j ≤ l → guard P r k j ⊆ core P r k i

def Chain : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {k l} {Y : Set V}, 0 < l → k+2*l+2 ≤ r →
    Y ⊆ {o}ᶜ → Tied G.a G.b (Torso.ordinary G o) Y →
    (Y ∩ area P r).Nonempty → Y ∩ area P r ⊆ core P r k l →
    Fences.Chain G.a G.b (Torso.ordinary G o) {o}ᶜ (low L P r k) Y (guard P r k) l

end GroupOptimization.GeneralDeltaIP.Blocks

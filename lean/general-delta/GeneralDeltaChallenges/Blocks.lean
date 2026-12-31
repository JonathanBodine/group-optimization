import GeneralDeltaChallenges.LiftGridStart

/-! # Adjoining the spoke contacts to consecutive rectangular blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

structure Tile (G : Scene E V) (o : V) (P : ℕ → ℕ → Set V)
    (r x y u v : ℕ) (B : Set V) : Prop where
  fits : Fits r x y u v
  sub : B ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) B
  contain : rect P x y u v ⊆ B
  onGrid : B ∩ area P r ⊆ rect P x y u v
  spoke : ∃ s ∈ B, Adj G.a G.b G.graph o s
  extra : ∃ S, Contact G o P r (x+1) (y+1) (u-1) (v-1) S ∧ B = rect P x y u v ∪ S

def Make : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {x y u v}, Fits r x y u v → x+w+4 ≤ u → y+w+4 ≤ v →
    ∃ B, Tile G o P r x y u v B

def Apart : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {x y u v x' y' u' v'} {B T : Set V},
    Tile G o P r x y u v B → Tile G o P r x' y' u' v' T →
    Rectangle.apart x y u v x' y' u' v' → Disjoint B T

end GroupOptimization.GeneralDeltaIP.Blocks

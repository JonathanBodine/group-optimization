import GeneralDeltaChallenges.LiftGrid

/-! # Separation and spoke contacts in the original wall array -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def blocks (a b : E → V) (H : Set E) (U X Y R : Set V) :=
  ∀ S ⊆ U, Tied a b H S → Disjoint S R → (S ∩ X).Nonempty → Disjoint S Y

structure Contact (G : Scene E V) (o : V) (P : ℕ → ℕ → Set V)
    (n x y u v : ℕ) (S : Set V) : Prop where
  sub : S ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) S
  live : (S ∩ rect P x y u v).Nonempty
  miss : Disjoint S (outer P n x y u v)
  spoke : ∃ w ∈ S, Adj G.a G.b G.graph o w

structure Ground (G : Scene E V) (o : V) (L : Set V)
    (P : ℕ → ℕ → Set V) (n w : ℕ) : Prop where
  layout : Layout G.a G.b (Torso.ordinary G o) P n
  low : L ⊆ {o}ᶜ
  rim : G.rim ⊆ insert o L
  inside : area P n ⊆ {o}ᶜ
  off : Disjoint L (area P n)
  stop : ∀ {x y u v}, Fits n x y u v →
    blocks G.a G.b (Torso.ordinary G o) {o}ᶜ (L ∪ outer P n x y u v)
      (middle P x y u v) (border P x y u v)
  mark : ∀ {x y u v}, Fits n x y u v → x+w ≤ u → y+w ≤ v →
    ∃ S, Contact G o P n x y u v S

def roads (G : Scene E V) (o : V) (Z : Set V) :=
  Torso.roads G.a G.b (Torso.ordinary G o) {o}ᶜ Z

structure Rim (G : Scene E V) (o : V) (L : Set V) (p : Fin 4 → V)
    (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  low : L ⊆ {o}ᶜ
  rim : G.rim ⊆ insert o L
  off : Disjoint L (area P n)
  corners : Set.range p ⊆ L
  tied : Tied G.a G.b (Torso.ordinary G o) L

structure Sheet [Fintype V] (G : Scene E V) (o : V) (L Z : Set V) (p : Fin 4 → V)
    (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  rim : Rim G o L p P n
  core : Torso.Core G o p Z
  pair : Paired G o Z P n
  tab : ArrayData Prod.fst Prod.snd (roads G o Z) p c d q Z (Rooms.view P Z) n

def Zone (G : Scene E V) (o : V) (Z : Set V) (p : Fin 4 → V)
    (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V) (n x y u v : ℕ)
    (R A : Set V) :=
  Window Prod.fst Prod.snd (roads G o Z) p c d q Z (Rooms.view P Z) n x y u v R A

structure Anchor (G : Scene E V) (o : V) (Z A R S : Set V) : Prop where
  low : S ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) S
  hit : (S ∩ Z).Nonempty
  miss : Disjoint (S ∩ Z) (A ∪ R)

def Anchors : Prop :=
  ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
    {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
    Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
    Anchor G o Z A R L ∧ Anchor G o Z A R (outer P n x y u v) ∧
    Anchor G o Z ((A ∪ R)ᶜ) R (middle P x y u v) ∧ R ⊆ border P x y u v

def Stop : Prop :=
  ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
    {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
    Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
    blocks G.a G.b (Torso.ordinary G o) {o}ᶜ (L ∪ outer P n x y u v)
      (middle P x y u v) (border P x y u v)

def Mark : Prop :=
  ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
    {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A T B : Set V},
    Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
    Zone G o Z p c d q P n (x+1) (y+1) (u-1) (v-1) T B →
    ¬ Torso.Clean G (Torso.ordinary G o) {o}ᶜ Z B →
    ∃ S, Contact G o P n x y u v S

end GroupOptimization.GeneralDeltaIP.LiftGrid

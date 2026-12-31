import GeneralDeltaChallenges.RailGrid
import GeneralDeltaChallenges.RailOrient

/-! # Placement of a row of triples and its auxiliary equalities -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

open RailGrid

abbrev Laces (p k : ℕ) := Fin p × Fin k

def route (v : Fin (p*4) → R → Rim n) (t : Fin 3 → Spot R) (i : Rung p) :=
  group v i.1 (t i.2)

def links (v : Fin (p*4) → R → Rim n) (u : Plan R M W k) (i : Laces p k) (b : Bool) :=
  group v i.1 (if b then u.stop i.2 else u.start i.2)

def passage (f : Rung p → Rim n) (i : Fin p) (a b : Fin 3) := region (f (i,a)) (f (i,b))

structure Strand (v : Fin (p*4) → R → Rim n) (dir : Bool)
    (f : Rung p → Rim n) (g : F → Bool → Rim n) : Prop where
  margin : ∀ i, safe (p*3+1) (f i)
  sideEq : ∀ i a b, side (f (i,a)) = side (f (i,b))
  order : ∀ i j, ord i < ord j → before dir (f i) (f j)
  through : ∃ a, ∀ i j l, passage f i j l ⊆ track v a
  safePin : ∀ i b, safe 1 (g i b)
  pinSide : ∀ i, side (g i false) = side (g i true)
  pinTrack : ∀ i, ∃ a, pinRange g i ⊆ track v a
  distinct : ∀ i j, i ≠ j → Disjoint (pinRange g i) (pinRange g j)
  avoid : ∀ i j a b, Disjoint (pinRange g i) (passage f j a b)

def Lay : Prop :=
  ∀ {R M W : Type} {n p k : ℕ} (v : Fin (p*4) → R → Rim n) (u : Plan R M W k)
    (a : R) (e : Fin 3 → Fin 3) (dir : Bool), Orderly v → (∀ i j, safe (p*3+1) (v i j)) →
    Located (together v) u a → forward v a = dir → Oriented dir v (u.target ∘ e) →
    Strand v dir (route v (u.target ∘ e)) (links v u)

def paired (f r : Rung p → Rim n) (i : Node p) :=
  if i.2.1 then r (i.1,i.2.2) else f (i.1,i.2.2)

def Match : Prop :=
  ∀ {R S I J : Type} {n p : ℕ} {v : Fin (p*4) → R → Rim n} {w : Fin (p*4) → S → Rim n}
    {dir : Bool} {f r : Rung p → Rim n} {g : I → Bool → Rim n} {j : J → Bool → Rim n},
    0 < p → Orderly v → Orderly w → independent v w →
    Strand v dir f g → Strand w (!dir) r j →
    Lines (paired f r) dir ∧ Pins (paired f r) (Sum.elim g j)

end GroupOptimization.GeneralDeltaIP.RailOrder

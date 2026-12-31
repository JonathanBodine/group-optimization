import GeneralDeltaChallenges.RailPlanEqual

/-! # Disjoint intervals for tracks and groups of four -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def precedes (s t : Set (Rim n)) := ∀ a ∈ s, ∀ b ∈ t, a < b

def separate (s t : Set (Rim n)) := precedes s t ∨ precedes t s

def hull (s : Set (Rim n)) := {x | ∃ a ∈ s, ∃ b ∈ s, a ≤ x ∧ x ≤ b}

def roles (v : Fin m → R → Rim n) (a : R) :=
  {x | ∃ i b, together v b a ∧ v i b = x}

def track (v : Fin m → R → Rim n) (a : R) := hull (roles v a)

def TrackOrder : Prop :=
  ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v →
    ∀ a b, ¬together v a b → separate (track v a) (track v b)

def Between : Prop :=
  ∀ {R S : Type} {n m l : ℕ} (v : Fin m → R → Rim n) (w : Fin l → S → Rim n),
    3 ≤ m → 3 ≤ l → Orderly v → Orderly w → independent v w →
    ∀ a b, separate (track v a) (track w b)

def item (i : Fin p) (j : Fin 4) : Fin (p*4) := finProdFinEquiv (i,j)

def group (v : Fin (p*4) → R → Rim n) (i : Fin p) (x : Spot R) := v (item i x.1) x.2

def positions (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) :=
  {x | ∃ b : Spot R, together v b.2 a ∧ group v i b = x}

def strip (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) := hull (positions v i a)

def InOrder : Prop :=
  ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
    ∀ (i j : Fin p), i < j → ∀ a, ∀ x ∈ strip v i a, ∀ y ∈ strip v j a,
      before (forward v a) x y

def StripOrder : Prop :=
  ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
    ∀ (i j : Fin p) a b, (i ≠ j ∨ ¬together v a b) → Disjoint (strip v i a) (strip v j b)

end GroupOptimization.GeneralDeltaIP.RailOrder

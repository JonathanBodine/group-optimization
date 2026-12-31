import GeneralDeltaChallenges.RailGridSide
import GeneralDeltaChallenges.RailsOrder

/-! # The two rails and the nested rungs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Node (p : ℕ) := Fin p × Bool × Fin 3
abbrev Rail (p : ℕ) := Fin p × Bool × Fin 2
abbrev Rung (p : ℕ) := Fin p × Fin 3
abbrev Joint (p : ℕ) := Rail p ⊕ Rung p

def endpoint (i : Rung p) (b : Bool) : Node p := (i.1,b,i.2)

def nose (e : Rail p) (t : Bool) : Node p :=
  (e.1,e.2.1,if t then e.2.2.succ else e.2.2.castSucc)

def terminal : Joint p → Bool → Node p := Sum.elim nose endpoint

def ord (i : Rung p) := finProdFinEquiv i

def region (a b : Rim n) := Set.Icc (min a b) (max a b)

def railRange (f : Node p → Rim n) (e : Rail p) :=
  region (f (nose e false)) (f (nose e true))

def pinRange (g : F → Bool → Rim n) (i : F) := region (g i false) (g i true)

structure Lines (f : Node p → Rim n) (dir : Bool) : Prop where
  margin : ∀ i, safe (p*3+1) (f i)
  sideEq : ∀ i b x y, side (f (i,b,x)) = side (f (i,b,y))
  order : ∀ b i j, ord i < ord j →
    Rails.before (if b then !dir else dir) (f (endpoint i b)) (f (endpoint j b))
  split : (∀ i j, f (endpoint i false) < f (endpoint j true)) ∨
    ∀ i j, f (endpoint i true) < f (endpoint j false)

structure Pins (f : Node p → Rim n) (g : F → Bool → Rim n) : Prop where
  margin : ∀ i x, safe 1 (g i x)
  sideEq : ∀ i, side (g i false) = side (g i true)
  distinct : ∀ i j, i ≠ j → Disjoint (pinRange g i) (pinRange g j)
  avoid : ∀ i e, Disjoint (pinRange g i) (railRange f e)

def tunnel (f : Node p → Rim n) (e : Rail p) := openSpan (f (nose e false)) (f (nose e true))

def slotSet (g : F → Bool → Rim n) (i : F) := closedSpan (g i false) (g i true)

def Rungs : Prop :=
  ∀ {n p : ℕ} {f : Node p → Rim n} {dir : Bool}, Lines f dir →
    ∃ w : Rung p → Set (Vertex n),
      (∀ i, cable (f (endpoint i false)) (f (endpoint i true)) (w i)) ∧
      (∀ i, Disjoint (w i) (Set.range rimCell)) ∧
      ∀ i j, i ≠ j → Disjoint (w i) (w j)

structure Surface (f : Node p → Rim n) (g : F → Bool → Rim n) : Prop where
  nodes : Injective (rimCell ∘ f)
  rails : ∀ i j, i ≠ j → Disjoint (tunnel f i) (tunnel f j)
  ends : ∀ i j, rimCell (f j) ∉ tunnel f i
  apart : ∀ i j, i ≠ j → Disjoint (slotSet g i) (slotSet g j)
  off : ∀ i j, rimCell (f j) ∉ slotSet g i
  avoid : ∀ i j, Disjoint (slotSet g i) (tunnel f j)

def Boundary : Prop :=
  ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
    Lines f dir → Pins f g → Surface f g

end GroupOptimization.GeneralDeltaIP.RailGrid

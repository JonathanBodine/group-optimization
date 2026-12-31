import GeneralDeltaChallenges.WallGraphPatch

/-! # Retaining a set of sites and some incident subdivided links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def cloth (W : Drawing a b X h) (S : Set (Site h)) :=
  W.nodes '' {m | Sum.elim (· ∈ S) (fun k ↦ lo h k.1 ∈ S ∧ hi h k.1 ∈ S) m}

def pad (W : Drawing a b X h) (S : Set (Site h)) :=
  W.nodes '' {m | Sum.elim (· ∈ S) (fun k ↦ lo h k.1 ∈ S ∨ hi h k.1 ∈ S) m}

def anchorAt (W : Drawing a b X h) (m : Tracks.Mark W.d) (v : Site h) :=
  Sum.elim (· = v) (fun k ↦ lo h k.1 = v ∨ hi h k.1 = v) m

def ClothTied : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (S : Set (Site h)), BoxGrid.Tied (lo h) (hi h) S →
    Tied a b Set.univ (cloth W S) ∧ Tied a b Set.univ (pad W S)

def NoTouch : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (S T : Set (Site h)), Disjoint S T → Disjoint (cloth W S) (pad W T)

def AnchorRead : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (m : Tracks.Mark W.d),
    (∀ v, anchorAt W m v → far 1 (owner W.d m) v) ∧
    ∀ S, (W.nodes m ∈ cloth W S ↔ ∀ v, anchorAt W m v → v ∈ S) ∧
      (W.nodes m ∈ pad W S ↔ ∃ v, anchorAt W m v ∧ v ∈ S)

def rect (h l u y z : ℕ) := Perimeter.box (col (r := h)) row l u y z

def Rect : Prop :=
  ∀ h l u y z, 2 ≤ l → l < u → u < 2*h → 2 ≤ y → y ≤ z → z < h →
    BoxGrid.Tied (lo h) (hi h) (rect h l u y z)

end GroupOptimization.GeneralDeltaIP.WallGraph

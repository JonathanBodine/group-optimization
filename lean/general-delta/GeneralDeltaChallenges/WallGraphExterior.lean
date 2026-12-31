import GeneralDeltaChallenges.WallGraphShell
import GeneralDeltaChallenges.WallGraphDivide

/-! # A region in which all bridge attachments are local -/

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

variable {p : ℕ}

def exterior (W : Drawing a b X h) (C : Reserve W p) (t g : ℕ) :=
  shell W t g ∪ ⋃ i, C.path i

def escapeDegree (p : ℕ) := 3 + p*p*2

def exteriorSize (p : ℕ) := quota (escapeDegree p) (p*p)

def Secure (W : Drawing a b X h) (B D : Set V) (d : ℕ) :=
  Disjoint B D ∧ ∀ x, W.nodes x ∈ B → ∀ y, W.nodes y ∉ D →
    bridge W D (W.nodes x) (W.nodes y) → far d (owner W.d x) (owner W.d y)

def ExteriorSupport : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (h : ℕ)
    (W : Drawing a b X h) (p : ℕ) (C : Reserve W p) (t g : ℕ)
    (R : Drawing a b X g), Aligned W R t t → 4 ≤ t → t + g + 4 ≤ h →
    (∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z) →
    Disjoint (Set.range R.nodes) (exterior W C t g) ∧
      ∃ Y, degree a b Y (escapeDegree p) ∧ Tied a b Y (exterior W C t g)

def Seal : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (p : ℕ) (C : Reserve W p) (t g : ℕ) (B D K : Set V),
    (∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z) →
    B ⊆ Set.range W.nodes → Disjoint B D →
    Blocked a b B (Set.range W.nodes ∪ exterior W C t g)ᶜ (exterior W C t g) D K →
    Secure W B D (spacing p)

end GroupOptimization.GeneralDeltaIP.WallGraph

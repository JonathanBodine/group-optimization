import GeneralDeltaChallenges.Rooms

/-! # Pairing adjacent columns and assigning the subdividing vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

open Wall Tracks

def cell (h i j : ℕ) :=
  {s : Site h | 2*i+1 ≤ col s ∧ col s ≤ 2*i+2 ∧ row s = j+1}

def raw (W : Drawing a b H h) (i j : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' cell h i j)

def cX (n : ℕ) (i : Fin 4) := ![0,n,n,0] i
def cY (n : ℕ) (i : Fin 4) := ![0,0,n,n] i

def Cells : Prop :=
  ∀ (h : ℕ), 5 ≤ h → h%2 = 1 →
    Layout (lo h) (hi h) Set.univ (cell h) (h-1) ∧
    (∀ i s, corner h i s → s ∈ cell h (cX (h-1) i) (cY (h-1) i)) ∧
    ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
      ∀ s ∈ cell h i j, ¬ rimSite s

def Expand : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
    let f := fun (S : Set (Site h)) ↦ W.nodes '' (owner W.d ⁻¹' S)
    (∀ S, Tied (lo h) (hi h) Set.univ S → Tied a b H (f S)) ∧
    ∀ S T, touch (lo h) (hi h) Set.univ S T → touch a b H (f S) (f T)

def Raw : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
    5 ≤ h → h%2 = 1 →
    Layout a b H (raw W) (h-1) ∧ area (raw W) (h-1) ⊆ Set.range W.nodes ∧
    (∀ i s, endPoint W i s → s ∈ raw W (cX (h-1) i) (cY (h-1) i)) ∧
    ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
      Disjoint (raw W i j) (outline W)

end GroupOptimization.GeneralDeltaIP.Rooms

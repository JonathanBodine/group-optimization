import GeneralDeltaChallenges.WallGraphWall

/-! # Perimeter and corners of an even wall -/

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

def rimSite (v : Site h) :=
  row v = 1 ∨ row v = h ∨ col v ≤ 2 ∨ 2*h ≤ col v + 1

def rimLink (i : Link h) :=
  (row (lo h i) = row (hi h i) ∧ (row (lo h i) = 1 ∨ row (lo h i) = h)) ∨
  (col (lo h i) ≤ 2 ∧ col (hi h i) ≤ 2) ∨
  (2*h ≤ col (lo h i) + 1 ∧ 2*h ≤ col (hi h i) + 1)

def rim (d : Link h → ℕ) : Set (Tracks.Mark d) :=
  {v | Sum.elim rimSite (fun i ↦ rimLink i.1) v}

def corner (h : ℕ) (i : Fin 4) (v : Site h) :=
  col v = ![2,2*h,2*h-1,1] i ∧ row v = ![1,1,h,h] i

def endPoint (W : Drawing a b X h) (i : Fin 4) (v : V) :=
  ∃ t, corner h i t ∧ W.nodes (.inl t) = v

def outline (W : Drawing a b X h) := W.nodes '' rim W.d

def joinsCorners (W : Drawing a b X h) (S : Set V) (i j : Fin 4) :=
  Tied a b Set.univ S ∧ (∃ v ∈ S, endPoint W i v) ∧ ∃ v ∈ S, endPoint W j v

def Cross (W : Drawing a b X h) (A : Set V) :=
  ∃ S ⊆ A, ∃ T ⊆ A, Disjoint S T ∧ joinsCorners W S 0 2 ∧ joinsCorners W T 1 3

def insideEdges (a b : M → V) (A : Set V) : Set M :=
  {e | a e ∈ A ∧ b e ∈ A}

def Corners : Prop :=
  ∀ h, 5 ≤ h → h%2 = 1 →
    (∀ i, ∃! v, corner h i v) ∧
    (∀ i v, corner h i v → rimSite v) ∧
    (∀ i j v, corner h i v → corner h j v → i = j)

def EndsInside : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
    2 ≤ h → Set.range W.nodes ⊆ vertices a b X

end GroupOptimization.GeneralDeltaIP.WallGraph

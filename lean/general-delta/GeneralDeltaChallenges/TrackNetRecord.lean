import GeneralDeltaChallenges.TrackNetPatterns

/-! # Charging row patterns to a vertex cover -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def alike (L : Plan A K n) (H : Set (Node K C n)) (x y : R) :=
  L.place x = L.place y ∧
  (∀ i, point (L.place x) i ∈ H →
      (i ≤ L.pos x ↔ i ≤ L.pos y) ∧ (L.pos x ≤ i ↔ L.pos y ≤ i)) ∧
    ∀ c, Sum.inr c ∈ H → A.entry x c = A.entry y c

def Record : Prop :=
  ∀ {R C S T K : Type} [Fintype K] [Fintype C] {n b : ℕ} {A : Chart R C S T}
    (L : Plan A K n) (H : Set (Node K C n)), H.ncard ≤ b →
    ∃ (I : Type) (_ : Fintype I) (z : R → I), Fintype.card I ≤ Fintype.card K * 8^b ∧
      ∀ x y, z x = z y → alike L H x y

def ConstantSide : Prop :=
  ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T}
    (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H →
    ∀ a i j, i ≤ j → point a i ∉ X → (∀ v, i ≤ v → v ≤ j → point a v ∉ H) →
      point a j ∉ X

def ReadPatterns : Prop :=
  ∀ {R C S T K I : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (X H : Set (Node K C n)) (z : R → I), covers (net L Set.univ) X H →
    (∀ x y, z x = z y → alike L H x y) → patterns A (node L ⁻¹' X) z

def CoverCut : Prop :=
  ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
    (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H → H.ncard ≤ b →
    cutOrder (normalized A) (node L ⁻¹' X) ≤ 2 * (Fintype.card K * 8^b)

def LayoutWidth : Prop :=
  ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
    (L : Plan A K n) (g : Node K C n → ℕ), layout (net L Set.univ) b g →
    linearWidth (normalized A) ≤ 2 * (Fintype.card K * 8^b)

end GroupOptimization.GeneralDeltaIP.TrackNet

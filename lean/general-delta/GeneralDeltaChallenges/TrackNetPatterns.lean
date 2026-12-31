import GeneralDeltaChallenges.TrackNetOrder

/-! # Width from the number of opposite row patterns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def patterns (A : Chart R C S T) (X : Set (R ⊕ C)) (z : R → I) :=
  ∀ r s, z r = z s → Sum.inl r ∉ X → Sum.inl s ∉ X →
    ∀ c, Sum.inr c ∈ X → A.entry r c = A.entry s c

def unit (A : Chart R C S T) (r : R) : Bits (R ⊕ C) :=
  Sum.elim (fun i ↦ if i = r then 1 else 0) (A.entry r)

def Units : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] (A : Chart R C S T),
    normalized A = Submodule.span (ZMod 2) (Set.range (unit A)) ∧
      finrank (ZMod 2) (normalized A) = Fintype.card R

def PatternRank : Prop :=
  ∀ {R C S T I : Type} [Fintype R] [Fintype C] [Fintype I] (A : Chart R C S T)
    (X : Set (R ⊕ C)) (z : R → I), patterns A X z →
    finrank (ZMod 2) (Binary.project (normalized A) X) ≤
      (Sum.inl ⁻¹' X).ncard + Fintype.card I

def PatternCut : Prop :=
  ∀ {R C S T I : Type} [Fintype R] [Fintype C] [Fintype I] (A : Chart R C S T)
    (X : Set (R ⊕ C)) (z : R → I), patterns A X z → patterns A Xᶜ z →
    cutOrder (normalized A) X ≤ 2 * Fintype.card I

end GroupOptimization.GeneralDeltaIP.TrackNet

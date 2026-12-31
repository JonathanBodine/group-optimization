import GeneralDeltaChallenges.TrackNetCut

/-! # Minimum separations and nested first sides -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

structure Least (G : V → V → Prop) (X Y A B : Set V) : Prop extends Split G X Y A B where
  best : ∀ C D, Split G X Y C D → (A ∩ B).ncard ≤ (C ∩ D).ncard
  small : ∀ C D, Split G X Y C D → (C ∩ D).ncard ≤ (A ∩ B).ncard → A.ncard ≤ C.ncard

def Minimum : Prop :=
  ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y : Set V), ∃ A B, Least G X Y A B

def Uncross : Prop :=
  ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y U W A B C D : Set V),
    X ⊆ U → W ⊆ Y → Split G X Y A B → Split G U W C D →
      Split G X Y (A ∩ C) (B ∪ D) ∧ Split G U W (A ∪ C) (B ∩ D) ∧
      ((A ∩ C) ∩ (B ∪ D)).ncard + ((A ∪ C) ∩ (B ∩ D)).ncard =
        (A ∩ B).ncard + (C ∩ D).ncard

def Nested : Prop :=
  ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y U W A B C D : Set V),
    X ⊆ U → W ⊆ Y → Least G X Y A B → Least G U W C D → A ⊆ C ∧ D ⊆ B

end GroupOptimization.GeneralDeltaIP.TrackNet

import GeneralDeltaChallenges.SceneryContract

/-! # Erasing readings without imposing equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag Replication

def Mask : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
    nonregularity (U.map (Device.keep S)) ≤ nonregularity U

def Sample : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (S : Set F) (u : F → E),
    nonregularity ((copies U u).map (Device.keep S)) ≤ nonregularity U

end GroupOptimization.GeneralDeltaIP.Scenery

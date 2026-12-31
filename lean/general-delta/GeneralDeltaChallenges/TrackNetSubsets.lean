import GeneralDeltaChallenges.TrackNetCohort

/-! # Induction on the number of active tracks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def Gather : Prop :=
  ∀ (f : ℕ → ℕ) (s b : ℕ), ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype K]
    {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
    (D : Fin k → Set (Node K C n)), Fintype.card K ≤ s → a ∉ U →
    limited L f → smallOn L U b → detours L U a i D → k ≤ r

def InSubsets : Prop :=
  ∀ (f : ℕ → ℕ) (s t : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K]
    {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K),
    Fintype.card K ≤ s → U.ncard ≤ t → limited L f → smallOn L U b

end GroupOptimization.GeneralDeltaIP.TrackNet

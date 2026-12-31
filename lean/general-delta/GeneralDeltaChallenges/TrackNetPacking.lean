import GeneralDeltaChallenges.TrackNetRecord

/-! # Reducing jump-path extraction to a packing bound on the track graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def limited (L : Plan A K n) (f : ℕ → ℕ) :=
  ∀ {m k : ℕ} (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
    simple p → Family L p x true → (∀ u, Injective (x u)) → k ≤ f m

def Packing : Prop :=
  ∀ (f : ℕ → ℕ) (s : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K] [Fintype C]
    {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
    Fintype.card K ≤ s → limited L f → constrained L b

def LimitedPlans : Prop :=
  ∀ h d t : ℕ, ∃ (s : ℕ) (f : ℕ → ℕ), ∀ {R C S T : Type}
    [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → ¬contains A d t →
    ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n), Fintype.card K ≤ s ∧ limited L f

def FromPacking : Prop := Packing → Extraction

end GroupOptimization.GeneralDeltaIP.TrackNet

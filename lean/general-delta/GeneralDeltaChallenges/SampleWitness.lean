import GeneralDeltaChallenges.SampleSeries

/-! # Extracting distinct witnesses for distinct binary rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

def Distinguish : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → Bits J) (n : ℕ),
    2^n ≤ (Set.range A).ncard →
    ∃ (f : Fin n → I) (g : Fin n → J), Injective (A ∘ f) ∧ Injective g ∧
      ∀ i j, i < j → A (f i) (g i) ≠ A (f j) (g i)

end GroupOptimization.GeneralDeltaIP.Sample

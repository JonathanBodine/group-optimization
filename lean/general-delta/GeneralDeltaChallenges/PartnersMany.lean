import GeneralDeltaChallenges.PartnersBound

/-! # Lifting unbounded errors to moving positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def ManyBreaks : Prop :=
  ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (breaks (M F)).ncard) →
    ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool),
      ∀ᶠ x in A.G.one, ¬keeps M (A.world x) (i.idx x) b

def ManyDifferences : Prop :=
  ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (differences F.data (M F)).ncard) →
    ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool) (c : Role A),
      ∀ᶠ z : X × X in A.G.pair, diff M (A.world z.1) (i.idx z.1) b (c.idx z.1) ≠
        diff M (A.world z.2) (i.idx z.2) b (c.idx z.1)

end GroupOptimization.GeneralDeltaIP.Partners

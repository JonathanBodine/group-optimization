import GeneralDeltaChallenges.RolesSides
import GeneralDeltaChallenges.PairDualBound

/-! # Finite proposals and their meaning on moving positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

abbrev Rule (h k : ℕ) := (F : Frame h k) → Label F.n → Label F.n

abbrev Family (h k : ℕ) := (F : Frame h k) → Matching F.n

def applyMate (M : Family h k) : Rule h k := fun F ↦ (M F).mate

def faithful (f : Rule h k) :=
  ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P) →
    ∀ (i : Role A) (b : Bool), ∃ j : Role A, consecutive P b i j ∧
      ∀ᶠ x in A.G.one, f (A.world x) (site (A.world x) (i.idx x),face P i (!b)) =
        (site (A.world x) (j.idx x),face P j b)

def Proposals : Prop := ∀ h k : ℕ, ∃ f : Rule h k, faithful f

def Completion : Prop :=
  ∀ {I : Type} [Fintype I] (f : I → I), Even (Fintype.card I) →
    ∃ g : I → I, Involutive g ∧ (∀ i, g i ≠ i) ∧
      ∀ i, f i ≠ i → f (f i) = i → g i = f i

def Exact : Prop :=
  ∀ {h k : ℕ} (f : Rule h k), faithful f →
    ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P) →
    ∀ (i j : Role A) (b : Bool), consecutive P b i j →
      ∀ᶠ x in A.G.one, f (A.world x) (site (A.world x) (i.idx x),face P i (!b)) =
        (site (A.world x) (j.idx x),face P j b)

def Repair : Prop :=
  ∀ {h k : ℕ} (f : Rule h k), faithful f → ∃ M : Family h k, faithful (applyMate M)

def CommonBounds : Prop :=
  ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) →
    (∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P)) →
    ∃ d : ℕ, ∀ F, (breaks (M F)).ncard ≤ d ∧ (differences F.data (M F)).ncard ≤ d

def FromProposals : Prop := ContactBound → SingleTest → Proposals → PairDual.Uniform

end GroupOptimization.GeneralDeltaIP.Partners

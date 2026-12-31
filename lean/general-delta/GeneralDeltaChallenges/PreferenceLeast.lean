import GeneralDeltaChallenges.PreferenceChoice

/-! # The chosen candidate has no earlier candidate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def Minimal : Prop :=
  ∀ {I : Type} (S : Set I) (r : I → I → Prop), S.Finite → S.Nonempty →
    (∀ i ∈ S, ¬r i i) → (∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ S, r i j → r j u → r i u) →
      ∃ i ∈ S, ∀ j ∈ S, ¬r j i

def Failure : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ), ¬ least F d i j (choice F d i j) →
    ∃ a b c, candidate F d i j a ∧ candidate F d i j b ∧ candidate F d i j c ∧
      earlier F d i a b ∧ earlier F d i b c ∧ (a = b ∨ ¬earlier F d i a c)

def FirstChoice : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
    ∀ᶠ x in A.G.one,
      let F := A.world x
      least F d (i.idx x) (j.idx x) (choice F d (i.idx x) (j.idx x))

def Closest : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
    ∃ u : Role A, consecutive P b i u ∧
      ∀ᶠ x in A.G.one, choice (A.world x) d (i.idx x) (j.idx x) = u.idx x

def Faithful : Prop := ∀ h k : ℕ, Partners.faithful (proposal h k)

end GroupOptimization.GeneralDeltaIP.Preference

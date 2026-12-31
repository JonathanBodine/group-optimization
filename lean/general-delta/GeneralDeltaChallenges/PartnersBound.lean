import GeneralDeltaChallenges.PartnersRule

/-! # Failures of adjacency and of paired reading cancellation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def keeps (M : Family h k) (F : Frame h k) (i : ℤ) (b : Bool) :=
  Mates.adjacent ((M F).mate (site F i,b)) ((M F).mate (site F (i+1),b))

def diff (M : Family h k) (F : Frame h k) (i : ℤ) (b : Bool) (c : ℤ) :=
  row F.data (site F i,b) (link F c) + row F.data ((M F).mate (site F i,b)) (link F c)

def regular (h k : ℕ) :=
  ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P)

def Stays : Prop :=
  ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) → regular h k →
    ∀ {X : Type} (A : Study X h k) (i : Role A) (b : Bool),
      ∀ᶠ x in A.G.one, keeps M (A.world x) (i.idx x) b

def Repeats : Prop :=
  ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) → regular h k →
    ∀ {X : Type} (A : Study X h k) (i : Role A) (b : Bool) (c : Role A),
      ∀ᶠ z : X × X in A.G.pair, diff M (A.world z.1) (i.idx z.1) b (c.idx z.1) =
        diff M (A.world z.2) (i.idx z.2) b (c.idx z.1)

end GroupOptimization.GeneralDeltaIP.Partners

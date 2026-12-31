import GeneralDeltaChallenges.OrientedCoordinates

/-! # Progression along a track and bracketing a switch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def run (i : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, left (A.world z.1) d (i.idx z.1) (i.idx z.2)

def across (i j : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, left (A.world z.1) d (i.idx z.1) (j.idx z.2)

def brace (i c : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, ∀ a,
    let F := A.world z.1
    pos F d (i.idx z.1) a < cut F d (track F (i.idx z.1)) (c.idx z.2) ∧
    cut F d (track F (i.idx z.1)) (c.idx z.1) < pos F d (i.idx z.2) a

def MatchTracks : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
    ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
      track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
      site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2)

def Direction : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool), ∃ d, run i b d

def Braced : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i c b d, brace i c b d → hits P i c ∧
      ∀ᶠ x in A.G.one, early (A.world x) d (track (A.world x) (i.idx x)) (c.idx x) = seen P i c b

def Detected : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i c b d, run i b d → hits P i c → brace i c b d

def Enabled : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i c : Role A) (b d : Bool), brace i c b d →
    ∀ᶠ x in A.G.one, active (A.world x) (track (A.world x) (i.idx x)) (c.idx x)

def Transfer : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j c : Role A) (b d e f : Bool),
    brace i c b d → brace j c b e →
    (∀ᶠ x in A.G.one, follows (A.world x)
      (track (A.world x) (i.idx x)) (track (A.world x) (j.idx x)) d f) → f = e

end GroupOptimization.GeneralDeltaIP.Oriented

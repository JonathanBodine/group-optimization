import GeneralDeltaChallenges.OrientedRun

/-! # Which of the two readings is encountered first -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def AtSite : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i c : ℤ), (Roles.extend F).jump i c = 1 →
    val F i (entry F d i) c = early F d (track F i) c ∧
    pos F d i (entry F d i) < cut F d (track F i) c ∧
    cut F d (track F i) c < pos F d i (!entry F d i)

def First : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i b d, run i b d →
      ∀ᶠ x in A.G.one, entry (A.world x) d (i.idx x) = face P i b

def Switched : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j c : ℤ) (a e : Bool),
    track F i = track F j → pos F d i a < pos F d j e →
      (val F i a c ≠ val F j e c ↔
        pos F d i a < cut F d (track F i) c ∧ cut F d (track F i) c < pos F d j e)

def Enclose : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i u v c : Role A) (b d a e : Bool),
    across i u b d → across v i b d →
    (∀ᶠ x in A.G.one,
      let F := A.world x
      track F (i.idx x) = track F (u.idx x) ∧
      pos F d (u.idx x) a < cut F d (track F (u.idx x)) (c.idx x) ∧
      cut F d (track F (u.idx x)) (c.idx x) < pos F d (v.idx x) e) →
    brace i c b d

end GroupOptimization.GeneralDeltaIP.Oriented

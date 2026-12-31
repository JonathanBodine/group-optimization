import GeneralDeltaChallenges.OrientedView

/-! # Coordinates and cuts in oriented tracks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def sign (d : Bool) (x : ℤ) := if d then -x else x

def track (F : Frame h k) (i : ℤ) := F.layout.place (site F i)

def pos (F : Frame h k) (d : Bool) (i : ℤ) (a : Bool) :=
  sign d (2*(F.layout.pos (site F i,a) : ℤ))

def cut (F : Frame h k) (d : Bool) (a : Fin k) (c : ℤ) :=
  sign d (2*(F.layout.gap a (link F c) : ℤ)-1)

def entry (F : Frame h k) (d : Bool) (i : ℤ) :=
  decide (pos F d i true < pos F d i false)

def early (F : Frame h k) (d : Bool) (a : Fin k) (c : ℤ) :=
  F.layout.base a (link F c) + if d then 1 else 0

def val (F : Frame h k) (i : ℤ) (a : Bool) (c : ℤ) :=
  reading (Roles.extend F) i c a

def left (F : Frame h k) (d : Bool) (i j : ℤ) :=
  ∀ a b, pos F d i a < pos F d j b

def Interval : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ),
    pos F d i (entry F d i) < pos F d i (!entry F d i) ∧
    entry F (!d) i = !entry F d i ∧
    (track F i = track F j → site F i ≠ site F j → left F d i j ∨ left F d j i) ∧
    (left F d i j ↔ left F (!d) j i)

def active (F : Frame h k) (a : Fin k) (c : ℤ) :=
  Segments.switches F.layout.place F.layout.pos a (F.layout.gap a (link F c))

def follows (F : Frame h k) (a b : Fin k) (d e : Bool) :=
  ∀ c t, active F a c → active F a t → active F b c → active F b t →
    cut F d a c < cut F d a t → cut F e b c ≤ cut F e b t

def CutLaw : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i c : ℤ) (x : Bool),
    (val F i x c = early F d (track F i) c ↔ pos F d i x < cut F d (track F i) c) ∧
    (val F i x c ≠ early F d (track F i) c ↔ cut F d (track F i) c < pos F d i x)

def Active : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j c : ℤ) (x y : Bool),
    track F i = track F j → pos F d i x < cut F d (track F i) c →
    cut F d (track F i) c < pos F d j y → active F (track F i) c

def Compatible : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (a b : Fin k) (d : Bool), ∃ e, follows F a b d e

end GroupOptimization.GeneralDeltaIP.Oriented

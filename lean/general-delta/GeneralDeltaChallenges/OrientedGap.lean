import GeneralDeltaChallenges.OrientedSite

/-! # Gaps between consecutive site segments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def inside (F : Frame h k) (i : ℤ) := 0 ≤ i ∧ i ≤ F.n

def later (F : Frame h k) (d : Bool) (i j : ℤ) :=
  inside F j ∧ track F i = track F j ∧ left F d i j

def gap (F : Frame h k) (d : Bool) (i j : ℤ) :=
  inside F i ∧ later F d i j ∧ ∀ t, later F d i t → t = j ∨ left F d j t

def nextSite (F : Frame h k) (d : Bool) (i : ℤ) :=
  if h : ∃ j, gap F d i j then h.choose else i

def passage {A : Study X h k} (i j : Role A) (b d : Bool) :=
  run i b d ∧ across j i b d ∧
    ∀ᶠ x in A.G.one, gap (A.world x) d (i.idx x) (j.idx x)

def Next : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i : ℤ),
    inside F i → (∃ t, later F d i t) → gap F d i (nextSite F d i)

def Unique : Prop :=
  ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j t : ℤ),
    gap F d i t → gap F d j t → i = j

def Passage : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b d : Bool), run i b d →
    ∃ j : Role A, j.idx = (fun x ↦ nextSite (A.world x) d (i.idx x)) ∧ passage i j b d

def PassOrder : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j : Role A) (b d : Bool), passage i j b d →
    run j b d ∧ across i j b d ∧ ¬same i j

end GroupOptimization.GeneralDeltaIP.Oriented

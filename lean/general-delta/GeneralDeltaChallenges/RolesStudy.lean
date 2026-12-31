import GeneralDeltaChallenges.AlignmentTwins
import GeneralDeltaChallenges.CrossObservations
import GeneralDeltaChallenges.SegmentsLayout

/-! # A family of finite paths and positions moving within them -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Frame (h k : ℕ) where
  n : ℕ
  pos : 0 < n
  data : Signal.Road n (Fin h) (Fin h)
  inc : path data
  valid : admissible data
  layout : Segments.Layout data k

def site (F : Frame h k) (i : ℤ) : Fin (F.n+1) :=
  ⟨i.toNat % (F.n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def link (F : Frame h k) (j : ℤ) : Fin F.n :=
  ⟨j.toNat % F.n,Nat.mod_lt _ F.pos⟩

def extend (F : Frame h k) : Data ℤ ℤ (Fin h) (Fin h) :=
  Timed.sub F.data (site F) (link F)

structure Study (X : Type) (h k : ℕ) where
  G : Series X
  world : X → Frame h k
  common : ∀ᶠ z : X × X in G.pair, world z.1 = world z.2

structure Role (A : Study X h k) where
  idx : X → ℤ
  move : moves A.G idx
  room : ∀ d : ℤ, ∀ᶠ x in A.G.one, d < idx x ∧ idx x + d < ((A.world x).n : ℤ)

variable {A : Study X h k}

def shift (i : Role A) (d : ℤ) : Role A where
  idx x := i.idx x + d
  move := i.move.mono fun _ h ↦ fun e ↦ h (add_right_cancel e)
  room e := by
    filter_upwards [i.room (e + |d|)] with x hx
    have := neg_le_abs d
    have := le_abs_self d
    omega

def same (i j : Role A) := ∀ᶠ x in A.G.one, i.idx x = j.idx x

def near (i j : Role A) := ∃ d, same i (shift j d)

abbrev Model (A : Study X h k) := Pattern (Role A) (Role A) (Fin h) (Fin h)

def observes (A : Study X h k) (P : Model A) :=
  Observes A.G (fun x ↦ extend (A.world x)) Role.idx Role.idx P

def Extend : Prop :=
  ∀ {h k : ℕ} (F : Frame h k), admissible (extend F) ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ F.n → 0 ≤ j → j < F.n →
      ((extend F).jump i j = 1 ↔ i = j ∨ i = j+1)

def Distant : Prop :=
  ∀ {X : Type} {h k : ℕ} (A : Study X h k) (i j : Role A),
    ∀ᶠ z : X × X in A.G.pair,
      (extend (A.world z.1)).jump (i.idx z.1) (j.idx z.2) = 0 ∧
      (extend (A.world z.2)).jump (i.idx z.2) (j.idx z.1) = 0

def Obtain : Prop :=
  ∀ {X : Type} {h k : ℕ} (A : Study X h k), ∃ P, observes A P

end GroupOptimization.GeneralDeltaIP.Roles

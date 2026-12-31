import GeneralDeltaChallenges.OrientedTest
import GeneralDeltaChallenges.PartnersRule

/-! # Choosing a partner among the candidates in a gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def candidate (F : Frame h k) (d : Bool) (i j u : ℤ) :=
  u = j ∨ (0 < u ∧ u < F.n ∧ Changes F d i j (u-1) ∧ Changes F d i j u)

def turn (F : Frame h k) (d : Bool) (i u : ℤ) :=
  decide (¬follows F (track F i) (track F u) d false)

def earlier (F : Frame h k) (d : Bool) (i u v : ℤ) :=
  val F u (!entry F (turn F d i u) u) v = early F (turn F d i u) (track F u) v

def least (F : Frame h k) (d : Bool) (i j u : ℤ) :=
  candidate F d i j u ∧ ∀ v, candidate F d i j v → ¬earlier F d i v u

def choice (F : Frame h k) (d : Bool) (i j : ℤ) :=
  if h : ∃ u, least F d i j u then h.choose else j

def proposal (h k : ℕ) : Partners.Rule h k := fun F r ↦
  let i := (r.1.val : ℤ)
  let d := decide (r.2 = entry F false i)
  let j := nextSite F d i
  let u := choice F d i j
  (site F u,entry F (turn F d i u) u)

variable {A : Study X h k}

def eligible (i j u : Role A) (d : Bool) :=
  ∀ᶠ x in A.G.one, candidate (A.world x) d (i.idx x) (j.idx x) (u.idx x)

def Recognize : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ i j b d, passage i j b d → ∀ u,
      eligible i j u d ↔ aligned P i u ∧ toward P b i u ∧ (same u j ∨ toward P b u j)

def Lift : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j : Role A) (b d : Bool), passage i j b d →
    ∀ f : X → ℤ, (∀ᶠ x in A.G.one, candidate (A.world x) d (i.idx x) (j.idx x) (f x)) →
      ∃ u : Role A, u.idx = f

def Turn : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i u b d, run i b d → aligned P i u →
    ∃ e, run u b e ∧ ∀ᶠ x in A.G.one, turn (A.world x) d (i.idx x) (u.idx x) = e

def Compare : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i u v b d, run i b d → aligned P i u → aligned P i v →
    ∀ᶠ x in A.G.one,
      earlier (A.world x) d (i.idx x) (u.idx x) (v.idx x) ↔ toward P b u v

end GroupOptimization.GeneralDeltaIP.Preference

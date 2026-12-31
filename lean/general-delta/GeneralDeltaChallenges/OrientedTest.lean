import GeneralDeltaChallenges.OrientedGap

/-! # The order of two sites facing the same gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def Changes (F : Frame h k) (d : Bool) (i j c : ℤ) :=
  val F i (!entry F d i) c ≠ val F j (entry F d j) c

def between (P : Model A) (b : Bool) (i j c : Role A) :=
  toward P b i c ∧ toward P b c j

def SideTest : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i c b, hits P i c →
      (reading P.inner i c (face P i (!b)) = seen P i c b ↔ toward P b i c)

def Shared : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j b d, passage i j b d → ∀ c, spatial P j c → brace i c b d

def GapOrder : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ i j b d, passage i j b d → aligned P i j ∧ toward P b i j

def ChangeTest : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ i j b d, passage i j b d → ∀ c,
      (∀ᶠ x in A.G.one, Changes (A.world x) d (i.idx x) (j.idx x) (c.idx x)) ↔
        hits P i c ∧ between P b i j c

end GroupOptimization.GeneralDeltaIP.Oriented

import GeneralDeltaChallenges.TimedBand

/-! # Putting both borders on a fixed alphabet -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def Preserve : Prop :=
  ∀ {R C S T E F : Type} (A : Chart R C S T) (B : Chart R C E F)
    (u : S → E) (v : T → F), valid A → B.entry = A.entry →
    (∀ i s, B.out i (u s) = A.out i s) → (∀ j t, B.feed j (v t) = A.feed j t) → valid B

def Pad : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {h d t : ℕ}
    (B : Band (Fin (d+1)) (Fin d) S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → Jump.path B → valid (tile B t) →
    ∃ D : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path D ∧ valid (tile D t)

def ChooseBand : Prop :=
  ∀ h d : ℕ, (∀ t, ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
    Jump.path B ∧ valid (tile B t)) →
    ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path B ∧ enough B

def FromPaths : Prop := PathBound → Border.Bounded

end GroupOptimization.GeneralDeltaIP.Timed

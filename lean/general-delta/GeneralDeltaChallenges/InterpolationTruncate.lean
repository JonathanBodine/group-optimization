import GeneralDeltaChallenges.InterpolationCover

/-! # Small submatrices certifying a failed rank edit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def truncate (f : J → Bits I) (R : Set J) (A : Set I) :=
  ∀ i ∉ A, 2*R.ncard < {a ∈ A | ∀ j ∈ R, f j i = f j a}.ncard

def columnBound (m : ℕ) := 2^m * (2*m+1)

def TruncateExists : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J),
    ∃ A, truncate f R A ∧ A.ncard ≤ columnBound R.ncard

def RestoreColumns : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
    (R : Set J) (A : Set I) (k : ℕ),
    truncate f R A → cost f R A k → cost f R Set.univ k

def SmallWitness : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    ¬ editRows f D k →
    ∃ R ⊆ D, R.ncard ≤ rowBound k ∧
      ∃ A, A.ncard ≤ columnBound (rowBound k) ∧ ¬ cost f R A k

end GroupOptimization.GeneralDeltaIP.Interpolation

import GeneralDeltaChallenges.InterpolationLocal

/-! # Extracting a uniformly bounded set of obstructing rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def far (f : J → Bits I) (C : Set I) (R : Set J) :=
  ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 4 < size C (f i - f j)

def covers (f : J → Bits I) (D : Set J) (C : Set I) (F : Set (Bits I)) :=
  ∀ i ∈ D, ∃ x ∈ F, size C (f i - x) ≤ 4

def FarOrCover : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (C : Set I) (k : ℕ),
    (∃ R ⊆ D, R.ncard ≤ 2^k+1 ∧ ¬ cost f R C k) ∨
    ∃ F : Set (Bits I), 0 ∈ F ∧ F.ncard ≤ 2^k+1 ∧ covers f D C F

def CoverBasis : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ)
    (F : Set (Bits I)), 0 ∈ F → covers f D Set.univ F → cost f D Set.univ k →
    ∃ v w : Fin k → Bits I, (∀ j, v j ∈ F) ∧ (changes v w).ncard ≤ 6*k ∧
      fits f D Set.univ (codes w)

def rowBound (k : ℕ) := 2^k + 1 + (2^k+1)^k * rowTree k (6*k)

def RowWitness : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    ¬ cost f D Set.univ k → ∃ R ⊆ D, R.ncard ≤ rowBound k ∧ ¬ cost f R Set.univ k

end GroupOptimization.GeneralDeltaIP.Interpolation

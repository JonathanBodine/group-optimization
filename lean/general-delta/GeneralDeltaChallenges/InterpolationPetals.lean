import GeneralDeltaChallenges.InterpolationTruncate

/-! # Rows with disjoint errors in a rank approximation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def petals (f : J → Bits I) (R : Set J) (u : Bits I) (p : ℕ) :=
  (∀ j ∈ R, wt (f j - u) = p) ∧
    ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (support (f i - u)) (support (f j - u))

def manyRows (n : ℕ) := 4*n*(n+1) + 2*n + 1

def Fiber : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (D : Set J) (g : J → I) (m n : ℕ),
    (g '' D).ncard ≤ m → m*n < D.ncard →
    ∃ R ⊆ D, n < R.ncard ∧ ∀ i ∈ R, ∀ j ∈ R, g i = g j

def DisjointErrors : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (x : Bits I) (n : ℕ),
    Set.InjOn f D → (∀ i ∈ D, wt (f i - x) ≤ 2) → manyRows n < D.ncard →
    ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p

def LargePetals : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k n : ℕ),
    editRows f D k → 2^k * manyRows n < finrank (ZMod 2) (rows f D) →
    ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p

end GroupOptimization.GeneralDeltaIP.Interpolation

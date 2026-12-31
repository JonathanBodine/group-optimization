import GeneralDeltaChallenges.LaminarZones

/-! # The rank cost of a simultaneous merge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def colorBound (n : ℕ) := 1 + n * (2^n * (2^(2*n^2) * 2^(n * (2*n^3))))

def edit (f g : J → Bits I) (R : Set J) (k : ℕ) :=
  finrank (ZMod 2) (rows (f-g) R) ≤ k

def ByColors : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (R U : Set J)
    (P : Set (Set I)) (K : Set I), U.ncard ≤ 2 * P.ncard^2 → K.ncard ≤ 2 * P.ncard^3 →
    (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) →
    (∀ i ∈ R, ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, sameCode f R U P K A x y →
      f i x - g i x = f i y - g i y) →
    edit (fun i ↦ (⋃₀ P).indicator (f i)) g R (colorBound P.ncard)

def Paint : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
    (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
    localFit f R P → testRows f R P U → testCols f R P K →
    ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) ∧
      ∀ i ∈ R, ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, sameCode f R U P K A x y →
        f i x - g i x = f i y - g i y

def MergeParts : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
    (P : Set (Set I)), parts P → (∀ A ∈ P, compatible f R A) →
    twice f R P → localFit f R P →
    ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) ∧
      edit (fun i ↦ (⋃₀ P).indicator (f i)) g R (colorBound P.ncard)

end GroupOptimization.GeneralDeltaIP.Laminar

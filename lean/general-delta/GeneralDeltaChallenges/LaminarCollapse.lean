import GeneralDeltaChallenges.LaminarRun

/-! # Finitely many merges under exclusion at rank-dependent lengths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def shrink (P : Set (Set I)) (A B : Set I) := insert (A ∪ B) (P \ {A,B})

def Shrink : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I)
    (P : Set (Set I)) (A B : Set I), parts P → initial f Set.univ P →
    A ∈ P → B ∈ P → A ≠ B → (∀ i, ∀ x ∉ A ∪ B, g i x = f i x) →
    compatible g Set.univ (A ∪ B) →
    parts (shrink P A B) ∧ (shrink P A B).ncard < P.ncard ∧
    ⋃₀ shrink P A B = ⋃₀ P ∧ initial g Set.univ (shrink P A B)

def Collapse : Prop :=
  ∀ H : ℕ → ℕ, (∀ a, 2 ≤ H a) → ∀ n r : ℕ, ∃ k ≥ r,
    ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (f g : J → Bits I),
      avoids f H k → edit f g Set.univ r →
      ∀ P, parts P → P.ncard ≤ n → ⋃₀ P = Set.univ → initial g Set.univ P →
      Interpolation.laminarCost f Set.univ k

def MatrixExclusion : Prop :=
  ∀ H : ℕ → ℕ, (∀ r, 2 ≤ H r) → ∃ k : ℕ, 1 ≤ k ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (A : Matrix J I (ZMod 2)),
      (∀ r ≤ k, ∀ B : Matrix J I (ZMod 2), (A - B).rank ≤ r → ¬forbidden B (H r)) →
      ∃ C : Matrix J I (ZMod 2), Interpolation.laminar C Set.univ ∧ (A - C).rank ≤ k

end GroupOptimization.GeneralDeltaIP.Laminar

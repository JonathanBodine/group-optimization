import GeneralDeltaChallenges.LaminarDivide

/-! # Accounting for removed rows and columns in a merge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def EditTriangle : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g h : J → Bits I) (R : Set J)
    (a b : ℕ), edit f g R a → edit g h R b → edit f h R (a+b)

def Restore : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (S : Set J)
    (A B : Set I) (r : ℕ), B ⊆ A → Interpolation.laminar g S →
    (∀ i ∈ S, support (g i) ⊆ B) → edit (fun i ↦ B.indicator (f i)) g S r →
    ∃ h, (∀ i, ∀ x ∉ A, h i x = f i x) ∧ compatible h Set.univ A ∧
      edit f h Set.univ (Sᶜ.ncard + (A \ B).ncard + r)

def FinishRoot : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
    compatible f Set.univ Set.univ → Interpolation.laminarCost f Set.univ 1

end GroupOptimization.GeneralDeltaIP.Laminar

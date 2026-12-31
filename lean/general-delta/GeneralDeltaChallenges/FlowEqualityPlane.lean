import GeneralDeltaChallenges.FlowEqualityGuard

/-! # Blocking edges with dependent transfer columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I V : Type} [Field K]

def Independent (W : Submodule K (U → K)) (x y : U → K) :=
  ∀ a b : K, a • x + b • y ∈ W → a = 0 ∧ b = 0

def plane (K : Type) [Field K] (x y : U → K) : Submodule K (U → K) :=
  Submodule.span K {x,y}

def space [Fintype I] (A : Matrix U I K) := LinearMap.range A.mulVecLin

def Clears [Fintype U] (f : I → Dart V) (s : U → State V) (P : Matrix U (State V) K)
    (W : Submodule K (U → K)) (X : Finset V) :=
  ∀ e, Access (directed f) (univ.image s) (both X) (leftEnd f e) →
    Access (directed f) (univ.image s) (both X) (rightEnd f e) →
    Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))

def PlaneCut : Prop :=
  ∀ {V I U : Type} [Fintype V] [Fintype I] [Fintype U] (f : I → Dart V)
    (p d : ℕ) (s : U → State V) (W : Submodule (Fn V I) (U → Fn V I)),
    (lift (Set.range f)).Pack univ p → finrank (Fn V I) W ≤ d →
    ∃ X : Finset V, X.card ≤ guardCost (d+p) p ∧
      Clears f s ((generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id) W X

end GroupOptimization.GeneralDeltaIP.Flow.Equality

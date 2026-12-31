import GeneralDeltaChallenges.RepairPinned

/-! # Removing the ambiguity of attainable marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def nullMarks (T : Relations.Rel E M) := attainable T Set.univ

def domain (T : Relations.Rel E M) := T.map (phys E M)

def Collapse (W : Space M) (h : Bits M →ₗ[ZMod 2] Bits M) :=
  LinearMap.ker h = W ∧ ∀ x, wt (h x) ≤ wt x

def CollapsePairs : Prop :=
  ∀ {M : Type} [Fintype M] (W : Space M), Generated W →
    ∃ h, Collapse W h

def CollapseSum : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M),
    PairGen T → PairGen R → Generated (nullMarks T ⊔ nullMarks R)

def CollapseEven : Prop :=
  ∀ {M : Type} [Fintype M] (W : Space M), Generated W → (∀ x ∈ W, ∑ i, x i = 0) →
    ∃ h, Collapse W h ∧ ∀ x, ∑ i, h x i = ∑ i, x i

def Descend : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M)
    (h : Bits M →ₗ[ZMod 2] Bits M), nullMarks T ≤ LinearMap.ker h →
    ∃ f : Bits E →ₗ[ZMod 2] Bits M, ∀ x ∈ T, f (phys E M x) = h (marks E M x)

def PairMap : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M)
    (h : Bits M →ₗ[ZMod 2] Bits M) (f : Bits E →ₗ[ZMod 2] Bits M),
    PairGen T → EvenMarks T → (∀ x, wt (h x) ≤ wt x) →
    (∀ x, ∑ i, h x i = ∑ i, x i) →
    (∀ x ∈ T, f (phys E M x) = h (marks E M x)) → Pair.Mapping (domain T) f

end GroupOptimization.GeneralDeltaIP.PairRepair

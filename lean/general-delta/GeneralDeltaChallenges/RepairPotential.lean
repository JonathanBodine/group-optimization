import GeneralDeltaChallenges.RepairDual

/-! # Pair generation detected by multiplication of potential readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def multiplicative (W : Space I) :=
  ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W

def GeneratedDual : Prop :=
  ∀ {I : Type} [Fintype I] (W : Space I), Generated W ↔ multiplicative (dual W)

def CoeffImage : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S D : Set E),
    dual (attainable (coeff T S) D) = attainable T (S \ D)

def CoeffTest : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
    PairGen (coeff T S) ↔ ∀ D ⊆ S, multiplicative (attainable T D)

def edgeRead (a b : E → J) (p : M → J) (S : Set E) :
    Bits J →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun e ↦ if e ∈ S then
    (LinearMap.proj (a e) : Bits J →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b e) else 0)
    (fun i ↦ LinearMap.proj (p i)))

def edgeSide (a b : E → J) (p : M → J) (S : Set E) :=
  LinearMap.range (edgeRead a b p S)

def EdgeSide : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
    (a b : E → J) (p : M → J) (S : Set E),
    let T := edgeSide a b p S
    Pair.Supported (domain T) S ∧ translation T ∧ (Injective p → freeInput T) ∧
      ∀ D ⊆ S, multiplicative (attainable T D)

def EdgePairs : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
    (a b : E → J) (p : M → J) (S : Set E),
    let T := coeff (edgeSide a b p S) S
    EvenMarks T ∧ PairGen T

end GroupOptimization.GeneralDeltaIP.PairRepair

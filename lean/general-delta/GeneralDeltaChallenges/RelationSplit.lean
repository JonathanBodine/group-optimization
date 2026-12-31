import GeneralDeltaChallenges.Relations

/-! # Separating the part carrying new marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {I : Type}

def carrying (U : Space I) (F : Set I) :=
  {x | Pair.Elementary U x ∧ (support x ∩ F).Nonempty}

def region (U : Space I) (F : Set I) := ⋃ x ∈ carrying U F, support x

def CarrierSplit : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (F : Set I),
    (∀ x ∈ carrying U F, (support x ∩ F).ncard = 2) →
      ∀ x ∈ U, (region U F).indicator x ∈ Submodule.span (ZMod 2) (carrying U F) ∧
        support x ∩ F ⊆ region U F

/-- If every elementary word touching F lifts by zeros on J, the
entire component on those labels is a direct summand. -/
def Detach : Prop :=
  ∀ {I : Type} [Fintype I] (T : Space I) (J F : Set I),
    let π := (Set.indicator (Jᶜ : Set I) : Bits I → Bits I)
    ∀ U : Space I, (∀ x, x ∈ U ↔ ∃ y ∈ T, π y = x) →
    (∀ x ∈ carrying U F, (support x ∩ F).ncard = 2 ∧ x ∈ T) →
    ∃ H : Set I, Disjoint H J ∧
      (∀ y ∈ T, H.indicator y ∈ T ∧ support (π y) ∩ F ⊆ H) ∧
      ∀ x, Pair.Elementary T x → support x ⊆ H → (support x ∩ F).ncard ≤ 2

end GroupOptimization.GeneralDeltaIP.Relations

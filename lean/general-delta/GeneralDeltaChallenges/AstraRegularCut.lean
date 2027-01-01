import GeneralDeltaChallenges.RepairChart
import GeneralDeltaChallenges.MarkLink

/-! # Minimum-cut exposure, B.2

Use the simultaneous evaluation embedding of the original space in the
coordinates of all forms. L and R index the two terminal lists, the
remaining coordinates index B. Ranks of lists are projection dimensions.
-/

noncomputable section
set_option autoImplicit false
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose

open Binary Relations PairRepair Block Module
open scoped Classical

variable {E : Type} (U : Space E) (L R : Set E)

def short (U : Space E) (O : Set E) :=
  {x | x ∈ U ∧ x ≠ 0 ∧ size O x ≤ 2}

def generated (U : Space E) (O : Set E) :=
  project U O = Submodule.span (ZMod 2) (restrictCoords (ZMod 2) O '' short U O)

def BasisOfPairs (U : Space E) (L R : Set E) :=
  ∃ D : Set (Bits E), Submodule.span (ZMod 2) D = U ∧
    LinearIndependent (ZMod 2) (Subtype.val : D → Bits E) ∧
    (∀ x ∈ D, size L x = 1 ∧ size R x = 1) ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (Function.support x) (Function.support y)

def MinimumCut : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (L R P : Set E),
    sees U Rᶜ → sees U Lᶜ → L ⊆ P → P ⊆ Rᶜ →
    (∀ Q, L ⊆ Q → Q ⊆ Rᶜ → cutOrder U P ≤ cutOrder U Q) →
    let Y := center U Pᶜ
    let Z := center U P
    (∃ J ⊆ P \ L, ∃ K ⊆ Pᶜ \ R,
      let H := center U (J ∪ K)
      chart Y J ∧ chart Z K ∧ finrank (ZMod 2) H = cutOrder U P ∧
      sees H L ∧ sees H R ∧ Disjoint Y Z ∧ Disjoint (Y ⊔ Z) H ∧ Y ⊔ Z ⊔ H = U) ∧
    ((∀ D ⊆ (L ∪ R)ᶜ, generated (center U D) (L ∪ R)) →
      ∀ D ⊆ (L ∪ R)ᶜ, sees (center U D) L → sees (center U D) R →
        BasisOfPairs (center U D) L R)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose

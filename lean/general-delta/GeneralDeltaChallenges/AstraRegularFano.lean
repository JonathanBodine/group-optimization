import GeneralDeltaChallenges.AstraRegularBasic
import GeneralDeltaChallenges.CliqueFano
import GeneralDeltaChallenges.Models
import GeneralDeltaChallenges.Relations

/-! # The seven-point obstruction and elementary estimates -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Module Replication Matrix
open scoped Classical

abbrev Point := {v : Fin 3 → ZMod 2 // v ≠ 0}

def evalPlane : Bits (Fin 3) →ₗ[ZMod 2] Bits Point :=
  LinearMap.pi fun i ↦
                       { toFun := fun x ↦ x ⬝ᵥ i.val
                         map_add' := fun _ _ ↦ add_dotProduct _ _ _
                         map_smul' := fun a x ↦ smul_dotProduct a x _ }

def fano : Space Point := LinearMap.range evalPlane

def FanoObstruction : Prop :=
  Fintype.card Point = 7 ∧ ¬ Regular fano ∧
    ∀ {E : Type} [Fintype E] (U : Space E), ¬ Regular U →
      HasMinor U fano ∨ HasMinor U (dual fano)

/-- B.15. Restricting X to the retained coordinates is equivalent
to varying the discarded portion arbitrarily. -/
def Estimates : Prop :=
  CutRestriction ∧ Paper.S2.MetricLaws ∧ Flag.Split ∧
  ∀ {E : Type} [Fintype E] (U V : Space E) (X : Set E),
    cutOrder U X ≤ cutOrder V X + 2 * distance U V ∧
    cutSum X (sectionSpace U X) (sectionSpace U Xᶜ) ≤ U ∧
    U ≤ cutSum X (project U X) (project U Xᶜ) ∧
    codimSum U (cutSum X (sectionSpace U X) (sectionSpace U Xᶜ)) = cutOrder U X ∧
    codimSum U (cutSum X (project U X) (project U Xᶜ)) = cutOrder U X ∧
    (Fintype.card E ≤ 6 → Regular U) ∧
    ∀ {F : Type} [Fintype F] (W : Space F),
      regularDistance (directSum U W) ≤ regularDistance U + regularDistance W ∧
      regularDistance (directSum U (⊥ : Space F)) = regularDistance U ∧
      ∀ p : F → E, Function.Surjective p → regularDistance (copies U p) = regularDistance U

end GroupOptimization.GeneralDeltaIP.Astra.Regular

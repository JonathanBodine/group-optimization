import GeneralDeltaChallenges.TableMerge

/-! # The chart cost of assigning separate blocks to all flexible clusters -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

open TableCut

def mask (X : Set E) : Chart E E where
  toFun x := X.indicator x
  map_add' x y := by ext e; by_cases h : e ∈ X <;> simp [h]
  map_smul' c x := by ext e; by_cases h : e ∈ X <;> simp [h]

def ChartCost : Prop :=
  ∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J] (f : Chart I E) (p : I → E)
    (P S T R : Set E) (m : ℕ) (s : J → Set E), Identity p f → Set.range p ⊆ P →
    TableCut.Family (LinearMap.range f) P S T R m s →
      ∃ (t : E → Option J) (g : Chart I E),
        (∀ j, ∀ e ∈ s j, t e = some j) ∧ (∀ e ∈ R, t e = none) ∧
        Identity p g ∧ loss f g ≤ 4*m ∧
        ∀ i e, e ∈ pool P S T R s → t (p i) ≠ t e → entry g i e = 0

def SpaceCost : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (f g : Chart I E),
    distance (LinearMap.range f) (LinearMap.range g) ≤ loss f g

end GroupOptimization.GeneralDeltaIP.TableEdit

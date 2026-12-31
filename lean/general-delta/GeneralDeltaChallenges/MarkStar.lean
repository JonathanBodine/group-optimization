import GeneralDeltaChallenges.Mark

/-! # Replacing a free three-edge star by pairwise differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type}

def differences : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x 0 + x 1, x 0 + x 2, x 1 + x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> abel
  map_smul' a x := by ext i; fin_cases i <;> simp [mul_add]

def deltaMap (ι : Type) :
    (ι ⊕ Fin 3 → ZMod 2) →ₗ[ZMod 2] (ι ⊕ Fin 3 → ZMod 2) where
  toFun x := Sum.elim (x ∘ Sum.inl) (differences (x ∘ Sum.inr))
  map_add' x y := by
    ext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_add differences (x ∘ Sum.inr) (y ∘ Sum.inr)) i
  map_smul' a x := by
    ext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_smul differences a (x ∘ Sum.inr)) i

/-- The freedom to change the star center means toggling the last three
coordinates together is a word. Their readings need not be independent. -/
def StarToTriangle : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2)),
    Regular V → Sum.elim (0 : ι → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ V →
      Regular (V.map (deltaMap ι))

end GroupOptimization.GeneralDeltaIP.Mark

import GeneralDeltaChallenges.Panel

/-! # Choosing compatible rational and binary coordinates at a cut -/

namespace GroupOptimization.GeneralDeltaIP.Separation

open Saturation Binary Replication Module

variable {K X Y : Type} [Field K]

def leftIn (K X Y : Type) [Field K] : (X → K) →ₗ[K] (X ⊕ Y → K) where
  toFun x := Sum.elim x 0
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

def rightIn (K X Y : Type) [Field K] : (Y → K) →ₗ[K] (X ⊕ Y → K) where
  toFun y := Sum.elim 0 y
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

/-- Supported words, indexed by the original left labels. -/
def left (U : Submodule K (X ⊕ Y → K)) : Submodule K (X → K) :=
  U.comap (leftIn K X Y)

/-- Supported words, indexed by the original right labels. -/
def right (U : Submodule K (X ⊕ Y → K)) : Submodule K (Y → K) :=
  U.comap (rightIn K X Y)

/-- Clear all private coordinates, retaining their labels. -/
def cleared {p q : ℕ} (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    Submodule K (X ⊕ Y → K) :=
  L ⊓ LinearMap.ker (read K (Sum.map I J))

def Exact (L : Submodule ℚ (X ⊕ Y → ℚ)) : Prop :=
  modTwo (left L) = left (modTwo L) ∧ modTwo (right L) = right (modTwo L)

/-- All rational and binary private rows and shared lifts can be chosen at
once. Only the section identities are assumed. -/
def Coordinates : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (L : Submodule ℚ (X ⊕ Y → ℚ)) (t : ℕ),
    Exact L → finrank ℚ L = finrank ℚ (left L) + finrank ℚ (right L) + t →
    ∃ (P : Panel X t) (Q : Panel Y t), Q.Exterior ∧ P.join Q = L ∧
      Display.space P.A = left L ∧ Display.space Q.A = right L ∧
      P.side.space = copies (modTwo L) Sum.inl ∧ Q.side.space = copies (modTwo L) Sum.inr

end GroupOptimization.GeneralDeltaIP.Separation

import GeneralDeltaChallenges.MarkExterior

/-! # Binary representations of internally four-connected regular spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

/-- Each edge keeps its original label. Distinct labels are allowed
to have the same ends unless simplicity has been proved. -/
structure Ends (ι V : Type) where
  tail : ι → V
  head : ι → V

def Ends.diff (G : Ends ι V) : (V → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun v e := v (G.head e) - v (G.tail e)
  map_add' x y := by ext i; simp; abel
  map_smul' a x := by ext i; simp [mul_sub]

def tension (G : Ends ι V) := LinearMap.range G.diff

def Classify : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)),
    Regular B → InternalFour B → 11 ≤ Fintype.card ι →
    ∃ (v : ℕ) (G : Ends ι (Fin v)), B = tension G ∨ dual B = tension G

end GroupOptimization.GeneralDeltaIP.Mark

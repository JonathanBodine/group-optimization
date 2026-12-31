import GeneralDeltaChallenges.CliquePoints

/-! # The vertices involved in affine dependencies of a complete list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {T : Type}

abbrev Arc (T : Type) := {e : T × T // e.1 ≠ e.2}

def pairValues (T : Type) : (T → ZMod 2) →ₗ[ZMod 2] (Arc T → ZMod 2) where
  toFun x e := x e.val.1 + x e.val.2
  map_add' x y := by ext i; simp; abel
  map_smul' a x := by ext i; simp [mul_add]

def Separates (V : Submodule (ZMod 2) (T → ZMod 2)) :=
  ∀ i j : T, i ≠ j → ∃ x ∈ V, x i ≠ x j

def involved [DecidableEq T] (V : Submodule (ZMod 2) (T → ZMod 2)) :=
  {i : T | Pi.single i 1 ∉ V}

def PresentPoints : Prop :=
  ∀ {T : Type} [Fintype T] [DecidableEq T] (V : Submodule (ZMod 2) (T → ZMod 2)),
    1 ∈ V → Separates V → Nonempty T →
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (A : Matrix M (Arc T) (ZMod 2)) (p : T → M → ZMod 2),
      Shows (V.map (pairValues T)) A ∧ Points A p ∧ involved V = Active p

def CopyLift : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ)) (q : κ → ι),
    ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = Replication.copies (modTwo L) q

def DifferenceBound : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {ι T : Type} [Fintype ι] [Fintype T] [DecidableEq T]
    (L : Submodule ℚ (ι → ℚ)) (V : Submodule (ZMod 2) (T → ZMod 2)) (q : Arc T → ι),
    rho L ≤ D → 1 ∈ V → Separates V →
    Replication.copies (modTwo L) q = V.map (pairValues T) → (involved V).ncard ≤ b

end GroupOptimization.GeneralDeltaIP.Clique

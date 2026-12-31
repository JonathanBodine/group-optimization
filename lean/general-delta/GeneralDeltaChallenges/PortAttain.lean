import GeneralDeltaChallenges.PortAtoms

/-! # Realizing every triangular direction by a private circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def active (K : Submodule ℚ (ι → ℚ)) (f : Form ι) := ∃ x ∈ K, f x ≠ 0

def BothActive : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    linked K → active K f → active K g →
    ∃ x, atom K x ∧ f x ≠ 0 ∧ g x ≠ 0

def named (i : Fin 3) : ℚ × ℚ := ![(1,0),(0,1),(1,1)] i

def Directions : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    triangle K f g → ∀ x, atom K x → ∀ i, x i ≠ 0 →
    (f x = 0 ∧ g x = 0) ∨
      ∃ (j : Fin 3) (a : ℚ), |a| = |x i| ∧ (f x,g x) = a • named j

def Attain : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    linked K → triangle K f g → active K f → active K g → active K (f-g) →
    ∀ j, ∃ x, atom K x ∧ (f x,g x) = named j

end GroupOptimization.GeneralDeltaIP.PortSign

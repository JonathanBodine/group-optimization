import GeneralDeltaChallenges.PortAtoms

/-! # Magnitudes of private circuits and one-row extensions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def observe (a : ι → ℤ) : Form ι where
  toFun x := (fun i ↦ (a i : ℚ)) ⬝ᵥ x
  map_add' := dotProduct_add _
  map_smul' _ _ := dotProduct_smul _ _ _

def append {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) : Matrix (Fin (r+1)) ι ℤ :=
  Matrix.of (Fin.cons a T)

def UniformTU : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ),
    T.IsTotallyUnimodular → uniform (dual (Cap.rowSpace T))

def ChannelTU : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ),
    (append T a).IsTotallyUnimodular → channel (dual (Cap.rowSpace T)) (observe a)

end GroupOptimization.GeneralDeltaIP.PortSign

import GeneralDeltaChallenges.WalkLP
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Presenting finite vertex and edge sets on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine

structure Numbering (W : Type) where
  n : ℕ
  e : Fin n ≃ W

namespace Numbering

variable {W T : Type} (L : Numbering W)

def fin (m : ℕ) : Numbering (Fin m) := ⟨m,Equiv.refl _⟩

def binary : Numbering Bool := ⟨2,finTwoEquiv⟩

def prod (R : Numbering T) : Numbering (W × T) :=
  ⟨L.n * R.n,finProdFinEquiv.symm.trans (Equiv.prodCongr L.e R.e)⟩

def sum (R : Numbering T) : Numbering (W ⊕ T) :=
  ⟨L.n + R.n,finSumFinEquiv.symm.trans (Equiv.sumCongr L.e R.e)⟩

def node : Numbering (Node W) := L.prod binary

def key (x : W) := Value.idx (L.e.symm x).val

def table (f : W → Value) := Value.vec L.n fun i ↦ f (L.e i)

def bits (S : Finset W) := L.table fun x ↦ .bit (decide (x ∈ S))

def edges (D : Finset (W × W)) := L.table fun x ↦ L.table fun y ↦ .bit (decide ((x,y) ∈ D))

def graph (G : Graph W) := L.table fun x ↦ L.table fun y ↦ .bit (decide (G.adj x y))

def weights (w : W → ℤ) := Value.integerVector (fun i ↦ w (L.e i))

def loads (f : W → W → ℤ) := Value.integerMatrix (Matrix.of fun i j ↦ f (L.e i) (L.e j))

end Numbering

end GroupOptimization.GeneralDeltaIP.Stable

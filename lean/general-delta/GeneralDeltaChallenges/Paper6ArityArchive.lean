import GeneralDeltaChallenges.Paper6ArityCharts

/-! # One binary algorithm outputting every network and every TU row basis -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Explicit

variable {m n v : ℕ}

structure Archive (R : Network m n v) where
  k : Fin n → ℕ
  e : ∀ j, Fin (R.piece j).p ⊕ Fin (k j) ≃ Fin (R.size j)

variable {R : Network m n v}

def Archive.data (D : Archive R) : Value :=
  .pair R.data (.vec n fun j ↦ packed (R.piece j).T (R.piece j).A (D.e j))

def Archive.Valid (D : Archive R) :=
  ∀ j, Charts.Ready (R.piece j).T (R.piece j).A (D.e j)

/-- The output includes all physical labels, site assignments, private
and export matrices, pivot and nonpivot columns, and both oriented
trace matrices. The signed labels and native columns are unchanged. -/
def CompleteCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {k : Ω → ℕ}
    {h m n : ∀ i, Fin (k i) → ℕ}
    {B : ∀ i j, Raw (h i j) (m i j) (n i j)},
    BitData src (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (.vec (k i) fun j ↦ (B i j).data)) →
    (∀ i j, (B i j).Ready) →
    ∃ (v : ∀ i, Fin (k i) → ℕ) (R : ∀ i j, Network (m i j) (n i j) (v i j))
      (D : ∀ i j, Archive (R i j)),
      BitData src (fun i ↦ .vec (k i) fun j ↦ (D i j).data) ∧
      ∀ i j, (R i j).Replaces (B i j) ∧ (D i j).Valid

end Explicit

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

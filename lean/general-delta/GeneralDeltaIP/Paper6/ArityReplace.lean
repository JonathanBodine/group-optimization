import GeneralDeltaIP.Paper6.ArityShrink

/-! # The single-block replacement theorem for arbitrary arity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

theorem depad (cert : ∃ (v : ℕ) (R : Network (m+1) n v), R.Valid B.pad) :
    ∃ (v : ℕ) (R : Network m n v), R.Valid B := by
  obtain ⟨v,R,ok⟩ := cert
  cases v with
  | zero =>
    have bad := Fintype.card_le_of_injective R.original ok.injective
    simp [Site] at bad
  | succ v => exact ⟨v,ok.shrink,ok.shrunk⟩

theorem replacement : Replacement := by
  intro h m n B ready
  exact depad (depad (depad (Plan.high ready.pad.pad.pad (by omega))))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

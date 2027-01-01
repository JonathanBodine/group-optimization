import GeneralDeltaChallenges.TerminalFrame
import GeneralDeltaChallenges.BitPrograms

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Appendix F.4. Separations by the ranks of both shores -/

variable {d n : ℕ}

def spanAt (A : Matrix (Fin d) (Fin n) ℚ) (X : Finset (Fin n)) :=
  Submodule.span ℚ (A.col '' (X : Set (Fin n)))

def rk (A : Matrix (Fin d) (Fin n) ℚ) (X : Finset (Fin n)) := finrank ℚ (spanAt A X)

def order (A : Matrix (Fin d) (Fin n) ℚ) (X : Finset (Fin n)) :=
  rk A X + rk A Xᶜ - A.rank

def Sep (A : Matrix (Fin d) (Fin n) ℚ) (k : ℕ) (X : Finset (Fin n)) :=
  k < rk A X ∧ k < rk A Xᶜ ∧ order A X = k

def Earlier (A : Matrix (Fin d) (Fin n) ℚ) (k : ℕ) :=
  ∀ j < k, ∀ X, ¬ Sep A j X

structure Request where
  d : ℕ
  n : ℕ
  k : ℕ
  A : Matrix (Fin d) (Fin n) ℚ
  small : k ≤ 2
  minimal : Earlier A k

def Request.src (i : Request) := Value.pair (.pair (.idx 1) (.rat 1))
  (.pair (.idx i.n) (.pair (.idx i.k) (.vec i.d fun j ↦ .rats (i.A j))))

def Request.answer (i : Request) (y : Value) :=
  (∃ X, Sep i.A i.k X ∧ y = .mask X) ∨
    (∀ X, ¬ Sep i.A i.k X) ∧ y = .mask (∅ : Finset (Fin i.n))

def Search : Prop := BitRun Request.src Request.answer

end GroupOptimization.GeneralDeltaIP.Astra.Host

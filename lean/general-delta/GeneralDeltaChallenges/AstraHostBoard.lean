import GeneralDeltaChallenges.AstraHostStandard

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Host data. Terminal zero is the reference terminal.

The m+1 terminal map on sum-zero vectors is recorded on the basis
e_(j+1) - e_0. Thus column zero of W is zero. -/

variable {m n d : ℕ}

def Dir {I : Type} (x y : I → ℤ) := x = y ∨ x = -y

def tab (A : Matrix (Fin d) (Fin n) ℤ) : Value := .vec d fun i ↦ .rats (overQ A i)

def numbers (x : Fin d → Fin n) : Value := .vec d fun i ↦ .idx (x i).val

structure Board (m : ℕ) where
  d : ℕ
  n : ℕ
  H : Matrix (Fin d) (Fin n) ℤ
  W : Matrix (Fin d) (Fin (m+1)) ℤ
  large : 3 ≤ m
  tu : H.IsTotallyUnimodular
  units : UnitColumns H
  nz : ∀ i, H.col i ≠ 0
  distinct : ∀ i j, Dir (H.col i) (H.col j) → i = j
  root : W.col 0 = 0
  indep : LinearIndependent ℚ ((overQ W).col ∘ Fin.succ)
  anchor : ∀ i j, i ≠ j → ∃ h, Dir (W.col i - W.col j) (H.col h)

namespace Board

variable (B : Board m)

def code : Value := .pair (.idx B.n) (.pair (tab B.H) (tab B.W))

def holds (Y : Finset (Fin B.n)) :=
  ∀ i, (overQ B.W).col i ∈ spanAt (overQ B.H) Y

def part (Y : Finset (Fin B.n)) := B.H.submatrix id (Y.orderEmbOfFin rfl)

def joint (Y : Finset (Fin B.n)) :=
  spanAt (overQ B.H) Y ⊓ spanAt (overQ B.H) Yᶜ

def anchors (Y : Finset (Fin B.n)) :=
  (B.holds Y ↔ ¬ B.holds Yᶜ) ∧
    (B.holds Y → ∀ i j h, Dir (B.W.col i - B.W.col j) (B.H.col h) →
      h ∈ Yᶜ → (overQ B.H).col h ∈ B.joint Y)

end Board

structure Shore (m : ℕ) extends Board m where
  k : ℕ
  Y : Finset (Fin n)
  small : k ≤ 2
  earlier : Earlier (overQ H) k
  cut : Sep (overQ H) k Y

end GroupOptimization.GeneralDeltaIP.Astra.Host

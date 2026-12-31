import GeneralDeltaChallenges.ShoreBlocks

/-! # From an encoded partition to a collection of integral readers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def masks (S : Family n) : Value := .vec n fun i ↦ .mask (S i)

def blocks (S : Family n) (D : Boards (Domain S) p) : Value :=
  .vec n fun i ↦ PortChart.boardData (D i)

def Compile : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
    (∀ i, Fitted (Cap.rowSpace (H i)) (S i)) →
    ∃ (p : ∀ i, Fin (n i) → ℕ) (D : ∀ i, Boards (Domain (S i)) (p i)),
      BitData src (fun i ↦ blocks (S i) (D i)) ∧
      ∀ i, (∀ j, p i j ≤ (S i j).card) ∧ Correct (Cap.rowSpace (H i)) (S i) (D i)

end GroupOptimization.GeneralDeltaIP.Shore

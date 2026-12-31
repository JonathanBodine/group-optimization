import GeneralDeltaChallenges.RegularShoreCode
import GeneralDeltaChallenges.RegularAugment

/-! # Presenting the boundary of a cut by zero, one, or three ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

abbrev Box (n p : ℕ) := Matrix (Fin n) (Fin p) (ZMod 2)

def parity (y : Fin p → ZMod 2) :=
  ∀ h : p = 3, y (Fin.cast h.symm 2) = y (Fin.cast h.symm 0) + y (Fin.cast h.symm 1)

structure Ports (U : Space n) (S : Finset (Fin n)) (F : Box n p) : Prop where
  count : p = 2 ^ order U S - 1
  kernel : ∀ x ∈ upper U S, x ᵥ* F = 0 ↔ x ∈ lower U S
  image : ∀ y, (∃ x ∈ upper U S, x ᵥ* F = y) ↔ parity y

def PortCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}
    {S : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
    (∀ i, order (space (A i)) (S i) ≤ 2) →
    ∃ (p : Ω → ℕ) (F : ∀ i, Box (n i) (p i)),
      (∀ i, Ports (space (A i)) (S i) (F i)) ∧
      SP E (fun i ↦ .idx (p i)) ∧ SP E (fun i ↦ matrix (F i))

end GroupOptimization.GeneralDeltaIP.RecoverRegular

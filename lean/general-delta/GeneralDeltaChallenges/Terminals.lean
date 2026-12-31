import GeneralDeltaChallenges.ShoreShift

/-! # Computable signed terminals on the three rows of a block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

variable {n t q f : ℕ}

abbrev Trio (t : ℕ) := Matrix (Fin 3) (Fin t) ℤ

def Legal (B : Trio t) := (∀ i, Simple (B i)) ∧ B 2 = B 0 + B 1

def active (B : Trio t) := univ.filter fun i ↦ ∃ j, B j i ≠ 0

def negative (B : Trio t) (v : Fin t) :=
  ∃ a ∈ active B, (∀ b ∈ active B, a ≤ b) ∧ a ≠ v ∧ ∃ j, B j a ≠ 0 ∧ B j a = B j v

def orientation (B : Trio t) (v : Fin t) : ℤ := if negative B v then -1 else 1

def Shared : Prop :=
  ∀ {t : ℕ} {B : Trio t}, Legal B → ∀ v ∈ active B, ∀ w ∈ active B,
    ∃ i, B i v ≠ 0 ∧ B i w ≠ 0

def Assign : Prop :=
  ∀ {t : ℕ} {B : Trio t}, Legal B → (active B).card ≤ 3 ∧ Signs (orientation B) ∧
    ∀ j, place (active B) (orientation B) (B j)

def delta (η : Fin t → ℤ) (v w : Fin t) : Fin t → ℤ :=
  fun i ↦ (if i = v then η v else 0) - (if i = w then η w else 0)

def Complete : Prop :=
  ∀ {t : ℕ} {B : Trio t}, Legal B → ∀ v ∈ active B, ∀ w ∈ active B, v ≠ w →
    ∃ j, B j = delta (orientation B) v w ∨ B j = -delta (orientation B) v w

def rows (A : Matrix (Fin (n*3)) (Fin t) ℤ) (i : Fin n) : Trio t :=
  A.submatrix (fun j ↦ (Shore.ports n).symm (.inl (i,j))) id

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def list (B : Trio t) : Value :=
  .pair (.mask (active B)) (.mask (univ.filter (negative B)))

def lists (A : Matrix (Fin (n*3)) (Fin t) ℤ) : Value :=
  .vec n fun i ↦ list (rows A i)

def Lists : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n t : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (n i * 3)) (Fin (t i)) ℤ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (A i)ᵀ) →
    SP E (fun i ↦ lists (A i))

end GroupOptimization.GeneralDeltaIP.Terminals

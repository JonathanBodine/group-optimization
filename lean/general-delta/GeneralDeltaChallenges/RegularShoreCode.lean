import GeneralDeltaChallenges.RegularShore
import GeneralDeltaChallenges.RegularCutCode

/-! # Binary programs for the two comparisons on each shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def up (B : Mat n) (S : Finset (Fin n)) := subrect B univ S

def down (B : Mat n) (S : Finset (Fin n)) :=
  up (checks (up (checks B) S)) S

def combine (B C : Mat n) := table (Matrix.of (Fin.append B.row C.row))

def ShoreMatrices : Prop :=
  ∀ {n : ℕ} (B : Mat n) S, space (up B S) = upper (space B) S ∧
    space (down B S) = lower (space B) S

def Combine : Prop :=
  ∀ {n : ℕ} (B C : Mat n), space (combine B C) = space B ⊔ space C

def ShoreCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ .mask (S i)) →
    SP E (fun i ↦ matrix (up (B i) (S i))) ∧ SP E (fun i ↦ matrix (down (B i) (S i)))

def CombineCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {C : ∀ i, Mat (n i)},
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ matrix (C i)) →
    SP E (fun i ↦ matrix (combine (B i) (C i)))

end GroupOptimization.GeneralDeltaIP.RecoverRegular

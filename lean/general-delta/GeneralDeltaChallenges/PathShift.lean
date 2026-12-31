import GeneralDeltaChallenges.EnvelopeRecovery

/-! # A bounded number of unknown corrections to a binary path matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathShift

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n s m t k : ℕ} {A F : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {S : Finset (Fin r)}
    {V W : Submodule (ZMod 2) (Fin n → ZMod 2)}

def rows (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin r)) :=
  A.submatrix (S.orderEmbOfFin rfl) id

def fits (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  ∃ D : Matrix (Fin r) (Fin s) (ZMod 2), IsPath (F + D * R)

def Pick : Prop :=
  ∀ {r n t : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)), W ≤ space A →
    finrank (ZMod 2) (space A) ≤ finrank (ZMod 2) W + t →
    ∃ S : Finset (Fin (keys A).card), (Sᶜ).card ≤ t ∧
      Bijective (fun x : W ↦ x.val ∘ order A ∘ (S.orderEmbOfFin rfl))

def Split : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin r)),
    space A = space (rows A S) ⊔ space (rows A Sᶜ) ∧
      Binary.codimSum (space A) (space (rows A S)) ≤ (Sᶜ).card

def Correct : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin (keys A).card))
    (Y : Matrix (Fin S.card) (Fin n) (ZMod 2)), space Y ≤ space A →
    Y.submatrix id (order A ∘ (S.orderEmbOfFin rfl)) = 1 →
    ∃ D : Matrix (Fin S.card) (Fin (Sᶜ).card) (ZMod 2), Y = rows (basis A) S + D * rows (basis A) Sᶜ

def Chart : Prop :=
  ∀ {r n t : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Envelope.contains (space A) t →
    ∃ S : Finset (Fin (keys A).card), (Sᶜ).card ≤ t ∧
      fits (rows (basis A) S) (rows (basis A) Sᶜ)

end GroupOptimization.GeneralDeltaIP.PathShift

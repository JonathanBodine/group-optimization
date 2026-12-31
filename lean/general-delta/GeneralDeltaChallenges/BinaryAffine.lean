import GeneralDeltaChallenges.BinaryDual
import GeneralDeltaChallenges.ForestSearch

/-! # Solving a binary linear system with the first coordinate fixed to one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)}

def pick (A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)) :=
  ForestCode.prefer 0 (nz ((checks A).col 0))

def solution (A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)) (j : Fin n) :=
  checks A (pick A) j.succ

def Affine : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)),
    (∃ v : Fin n → ZMod 2, A *ᵥ Fin.cons 1 v = 0) →
    A *ᵥ Fin.cons 1 (solution A) = 0

def AffineCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i+1)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ vector (solution (A i)))

end GroupOptimization.GeneralDeltaIP.BinaryCode

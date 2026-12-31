import GeneralDeltaChallenges.Main
import GeneralDeltaChallenges.Regularity
import GroupOptimization.Minimization.Programs

/-! # Explicit binary matrix operations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}

def nz (x : Fin n → ZMod 2) : Finset (Fin n) := {i | x i ≠ 0}

def vector (x : Fin n → ZMod 2) := Value.vec n fun i ↦ .bit (decide (x i ≠ 0))

def matrix (A : Matrix (Fin r) (Fin n) (ZMod 2)) := Value.vec r fun i ↦ vector (A i)

def space (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range A.row)

def scalar (x : ZMod 2) := Value.bit (decide (x ≠ 0))

def Dot : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {x y : ∀ i, Fin (n i) → ZMod 2},
    SP E (fun i ↦ vector (x i)) → SP E (fun i ↦ vector (y i)) →
    SP E (fun i ↦ scalar (x i ⬝ᵥ y i))

def Product : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (p i)) (ZMod 2)},
    SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (A i * B i))

end GroupOptimization.GeneralDeltaIP.BinaryCode

import GeneralDeltaChallenges.BinaryTable

/-! # Eliminating an arbitrary list of binary rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def scan (A : Matrix (Fin r) (Fin n) (ZMod 2)) : ℕ → Matrix (Fin n) (Fin n) (ZMod 2)
  | 0 => 0
  | t+1 => if h : t < r then extend (scan A t) (A ⟨t,h⟩) else scan A t

def table (A : Matrix (Fin r) (Fin n) (ZMod 2)) := scan A r

def Sweep : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Reduced (table A) ∧ space (table A) = space A

def ExtendCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)}
    {x : ∀ i, Fin (n i) → ZMod 2},
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ vector (x i)) →
    SP E (fun i ↦ matrix (extend (B i) (x i)))

def TableCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ matrix (table (A i)))

end GroupOptimization.GeneralDeltaIP.BinaryCode

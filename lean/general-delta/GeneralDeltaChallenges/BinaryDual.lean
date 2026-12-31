import GeneralDeltaChallenges.BinarySweep

/-! # Kernels and coordinate bases by binary elimination -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def checks (A : Matrix (Fin r) (Fin n) (ZMod 2)) := (1 - table A)ᵀ

def keys (A : Matrix (Fin r) (Fin n) (ZMod 2)) := pivots (table A)

def order (A : Matrix (Fin r) (Fin n) (ZMod 2)) : Fin (keys A).card → Fin n :=
  (keys A).orderEmbOfFin rfl

def basis (A : Matrix (Fin r) (Fin n) (ZMod 2)) := (table A).submatrix (order A) id

def Dual : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    space (checks A) = Binary.dual (space A)

def BasisResult : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    space (basis A) = space A ∧ (basis A).submatrix id (order A) = 1 ∧
    LinearIndependent (ZMod 2) (basis A).row ∧ (keys A).card = A.rank

def DualCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ matrix (checks (A i)))

def BasisCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ .idx (A i).rank) ∧
    SP E (fun i ↦ Value.vec (keys (A i)).card fun j ↦ .idx (order (A i) j).val) ∧
    SP E (fun i ↦ matrix (basis (A i)))

end GroupOptimization.GeneralDeltaIP.BinaryCode

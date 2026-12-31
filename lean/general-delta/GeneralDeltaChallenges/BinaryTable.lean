import GeneralDeltaChallenges.BinaryCode

/-! # A square binary table indexed by the pivot positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def pivots (B : Matrix (Fin n) (Fin n) (ZMod 2)) : Finset (Fin n) :=
  {i | B i ≠ 0}

def Reduced (B : Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ∀ j ∈ pivots B, ∀ i, B i j = if i = j then 1 else 0

def residual (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :=
  x - x ᵥ* B

def clear (B : Matrix (Fin n) (Fin n) (ZMod 2)) (w : Fin n → ZMod 2) (p : Fin n) :=
  Matrix.of fun i ↦ if i = p then w else B i - B i p • w

def extend (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :=
  let w := residual B x
  if h : (nz w).Nonempty then clear B w ((nz w).min' h) else B

def Fixed : Prop :=
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
    ∀ x, x ∈ space B ↔ residual B x = 0

def Dimension : Prop :=
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
    finrank (ZMod 2) (space B) = (pivots B).card

def Extend : Prop :=
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
    ∀ x, Reduced (extend B x) ∧ space (extend B x) = space B ⊔ Submodule.span (ZMod 2) {x}

end GroupOptimization.GeneralDeltaIP.BinaryCode

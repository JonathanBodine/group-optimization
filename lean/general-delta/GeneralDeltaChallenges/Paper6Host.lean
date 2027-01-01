import GeneralDeltaChallenges.Paper6Arity
import GeneralDeltaChallenges.PortFundamental
import GeneralDeltaChallenges.BlockGood

/-! # Arbitrary-arity normalized TU blocks for Theorem 6.3

The final coordinate of the local signed trace is implicit. It may
be the ground. Zero exports are obtained by choosing the two endpoints
equal. The local chart is given in physical coordinates and its unit
columns are named, so no physical column is inserted or reordered.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Matrix PortSign PortMinor Function Binary
open scoped Classical

namespace Local

variable {h n m : ℕ}

abbrev Site (m : ℕ) := Fin (m+1)
abbrev Link (m : ℕ) := {p : Site m × Site m // p.1 < p.2}
abbrev Labels (m n : ℕ) := Fin n ⊕ Link m

def unit {R : Type} [Ring R] (v : Site m) : Fin m → R :=
  fun i ↦ if i.castSucc = v then 1 else 0

def root {R : Type} [Ring R] (v w : Site m) : Fin m → R :=
  unit v - unit w

def incidence (m : ℕ) : Matrix (Fin m) (Link m) ℤ :=
  Matrix.of fun i j ↦ root j.val.1 j.val.2 i

def star (i : Fin m) : Link m := ⟨(i.castSucc,Fin.last m),i.castSucc_lt_last⟩

structure Input (h m n : ℕ) where
  privateRows : Matrix (Fin h) (Fin n) ℤ
  exportRows : Matrix (Fin m) (Fin n) ℤ
  pivot : Fin h → Fin n

namespace Input

variable (B : Input h m n)

def board : Matrix (Fin (h+m)) (Labels m n) ℤ :=
  (Matrix.fromBlocks B.privateRows 0 B.exportRows (incidence m)).submatrix
    finSumFinEquiv.symm id

def base : Fin (h+m) → Labels m n :=
  Sum.elim (Sum.inl ∘ B.pivot) (Sum.inr ∘ star) ∘ finSumFinEquiv.symm

structure Ready : Prop where
  tu : B.privateRows.IsTotallyUnimodular
  normal : B.privateRows.submatrix id B.pivot = 1
  clear : B.exportRows.submatrix id B.pivot = 0
  coherent : ∀ x, atom (dependencies (overQ B.privateRows)) x →
    (∃ j, x j = 1) → ∃ a b : Site m, overQ B.exportRows *ᵥ x = root a b

end Input
end Local

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

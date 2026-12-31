import GeneralDeltaChallenges.PriceLP

/-! # Integral primal and dual certificates at independent scales -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

structure Problem (I J : Type) where
  A : Matrix I J ℤ
  b : I → ℤ
  c : J → ℤ

variable (P : Problem I J)

def Problem.Ok : Prop :=
  (∃ x : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i ↦ (P.b i : ℚ))) ∧
  ∀ z : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ z ≤ 0 →
    (fun j ↦ (P.c j : ℚ)) ⬝ᵥ z ≤ 0

def Problem.Small (B : ℕ) := ∀ i j, (P.A i j).natAbs.size ≤ B

structure Witness (I J : Type) where
  p : ℕ
  q : ℕ
  x : J → ℤ
  y : I → ℤ

structure Problem.Cert (Z : Witness I J) : Prop where
  pos : 0 < Z.p
  denom : 0 < Z.q
  primal : P.A *ᵥ Z.x ≤ (Z.p : ℤ) • P.b
  nonneg : 0 ≤ Z.y
  dual : P.Aᵀ *ᵥ Z.y = (Z.q : ℤ) • P.c
  tight : (Z.q : ℤ) * (P.c ⬝ᵥ Z.x) = (Z.p : ℤ) * (P.b ⬝ᵥ Z.y)

def OptimalPair : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (P : Problem I J),
    P.Ok → ∃ Z, P.Cert Z

variable {m n : ℕ}

def Problem.input (D : Problem (Fin m) (Fin n)) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.integerMatrix D.A) (.pair (.integerVector D.b) (.integerVector D.c)))

def Witness.output (Z : Witness (Fin m) (Fin n)) : Value :=
  .pair (.pair (.rat Z.p) (.integerVector Z.x))
    (.pair (.rat Z.q) (.integerVector Z.y))

def Program : Prop :=
  ∀ B : ℕ, ∃ (code : ICode) (d e : ℕ),
    ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.Ok →
      Runs code d e (m+n) P.input fun out ↦ ∃ Z, P.Cert Z ∧ out = Z.output

end GroupOptimization.GeneralDeltaIP.FiniteLP

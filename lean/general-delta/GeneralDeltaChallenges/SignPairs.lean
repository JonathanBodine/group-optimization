import GeneralDeltaChallenges.BinaryDual

/-! # Signing a new row by tests on pairs of its occupied columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def stack (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ) :
    Matrix (Fin (r+1)) (Fin n) ℤ := Matrix.of (Fin.cons x B)

def allowed (S : Finset (Fin n)) (a b j : Fin n) := j ∉ S ∨ j = a ∨ j = b

def mask (S : Finset (Fin n)) (a b : Fin n) (B : Matrix (Fin r) (Fin n) ℤ) :=
  Matrix.of fun i j ↦ if allowed S a b j then B i j else 0

def Signs (S : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∀ j, if j ∈ S then |x j| = 1 else x j = 0

def Local (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (mask S a b (stack B x)).IsTotallyUnimodular

def touch (B : Matrix (Fin r) (Fin n) ℤ) (a b : Fin n) := ∃ i, B i a ≠ 0 ∧ B i b ≠ 0

def tail (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :=
  Relation.ReflTransGen (fun a b ↦ touch B a b ∧ b ∉ S)

def Masked : Prop :=
  ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ), B.IsTotallyUnimodular →
    ∀ S a b, (mask S a b B).IsTotallyUnimodular

def PairRatio : Prop :=
  ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
    (x y : Fin n → ℤ), Signs S x → Signs S y → Local B S x → Local B S y →
    ∀ a ∈ S, ∀ b ∈ S, ∀ j, tail B S a j → touch B j b → x a * y a = x b * y b

def PairSuffices : Prop :=
  ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
    (x y : Fin n → ℤ), Signs S x → Signs S y → (stack B x).IsTotallyUnimodular →
    (Local B S y ↔ (stack B y).IsTotallyUnimodular)

end GroupOptimization.GeneralDeltaIP.SignTable

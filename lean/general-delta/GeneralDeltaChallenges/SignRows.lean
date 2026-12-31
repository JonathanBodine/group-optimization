import GeneralDeltaChallenges.SignCode

/-! # Constructing a totally unimodular signing of a binary matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def fill (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ) :=
  Matrix.of fun j ↦ if j = i then x else B j

def stage (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ℕ → Matrix (Fin r) (Fin n) ℤ
  | 0 => 0
  | t+1 => let B := stage A t
           if h : t < r then
             fill B ⟨t,h⟩ (choose B (BinaryCode.nz (A ⟨t,h⟩)))
           else B

def signed (A : Matrix (Fin r) (Fin n) (ZMod 2)) := stage A r

def Matches (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin r) (Fin n) ℤ) (t : ℕ) :=
  ∀ i, Signs (if i.val < t then BinaryCode.nz (A i) else ∅) (B i)

def Signable (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  ∃ B : Matrix (Fin r) (Fin n) ℤ,
    B.IsTotallyUnimodular ∧ B.map (Int.castRingHom (ZMod 2)) = A

def CanExtend : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin r) (Fin n) ℤ)
    (i : Fin r), Signable A → Matches A B i.val → B.IsTotallyUnimodular →
    ∃ x, Signs (BinaryCode.nz (A i)) x ∧ (stack B x).IsTotallyUnimodular

def Stages : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (t : ℕ),
    Matches A (stage A t) t ∧ (Signable A → (stage A t).IsTotallyUnimodular)

def Signing : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    (signed A).map (Int.castRingHom (ZMod 2)) = A ∧
    (∀ i j, |signed A i j| ≤ 1) ∧ (Signable A ↔ (signed A).IsTotallyUnimodular)

end GroupOptimization.GeneralDeltaIP.SignTable

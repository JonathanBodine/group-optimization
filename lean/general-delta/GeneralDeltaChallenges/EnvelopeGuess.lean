import GeneralDeltaChallenges.EnvelopeError

/-! # Majorities of five combinations of at most two chart rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def majority (y : Fin 5 → Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  if 3 ≤ #{i | y i j ≠ 0} then 1 else 0

def guess (A : Matrix (Fin r) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :=
  ∃ f : Fin 5 → Fin (keys A).card → ZMod 2,
    (∀ i, (nz (f i)).card ≤ 2) ∧ majority (fun i ↦ f i ᵥ* basis A) = v

def learned (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Submodule.span (ZMod 2) {v | v ∈ miss A W ∧ guess A v}

def light (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
    {S : Finset (Fin m)} (h : ↥S → Fin m → ZMod 2) : Finset (↥S) :=
  {i : ↥S | (nz (takeKeys A (diff (ZMod 2) a c (h i)))).card ≤ 2}

def Five : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) (x : Fin 5 → Fin n → ZMod 2),
    (∀ i, delta A (x i) = v) →
    (∀ i, (nz (takeKeys A (x i))).card ≤ 2) →
    (∀ j, #{i | x i j ≠ 0} ≤ 2) → guess A v

def LightBound : Prop :=
  ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
    let W := tension (ZMod 2) a c
    let S := bad A a c (learned A W)
    ∀ h : ↥S → Fin m → ZMod 2, Slices S h →
      (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W)

def BadBound : Prop :=
  ∀ {r n m b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
    let W := tension (ZMod 2) a c
    Binary.codimSum (space A) W ≤ b → (bad A a c (learned A W)).card ≤ 12 * 2^b

end GroupOptimization.GeneralDeltaIP.Envelope

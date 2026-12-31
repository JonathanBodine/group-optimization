import GeneralDeltaChallenges.Envelope

/-! # Encoding the b rows by at most ten times b index triples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

abbrev Slots (b k : ℕ) := Finset (Fin b × Fin 5 × Fin k)

def coefficients {b k : ℕ} (L : Slots b k) (i : Fin b) :
    Matrix (Fin 5) (Fin k) (ZMod 2) :=
  Matrix.of fun j t ↦ if (i,j,t) ∈ L then 1 else 0

def decoded (A : Matrix (Fin r) (Fin n) (ZMod 2)) {b : ℕ} (L : Slots b (keys A).card) :
    Matrix (Fin b) (Fin n) (ZMod 2) :=
  Matrix.of fun i ↦ majority (coefficients L i * basis A)

def Encodable : Prop :=
  ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin b) (Fin n) (ZMod 2)), (∀ i, guess A (B i)) →
    ∃ L : Slots b (keys A).card, L.card ≤ 10*b ∧ decoded A L = B

def MajorityCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {Y : ∀ i, Matrix (Fin 5) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (Y i)) →
    SP E (fun i ↦ vector (majority (Y i)))

def Enumerate : Prop :=
  ∀ (b : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin b) (Fin (n i)) (ZMod 2)),
      SP E (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
      ∀ i (B : Matrix (Fin b) (Fin (n i)) (ZMod 2)), (∀ t, guess (A i) (B t)) → ∃ j, F i j = B

end GroupOptimization.GeneralDeltaIP.Envelope

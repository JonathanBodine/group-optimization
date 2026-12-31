import GeneralDeltaChallenges.EnvelopeGuess
import GeneralDeltaChallenges.EnvelopeCollapse

/-! # A short list containing a near extension with a large graphic subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def contains (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (t : ℕ) :=
  ∃ Y, IsGraphic Y ∧ Y ≤ V ∧ finrank (ZMod 2) V ≤ finrank (ZMod 2) Y + t

def enlarge (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin b) (Fin n) (ZMod 2)) :=
  Matrix.of (Fin.append A.row B.row)

def LearnedBasis : Prop :=
  ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)), Binary.codimSum (space A) W ≤ b →
    ∃ B : Matrix (Fin b) (Fin n) (ZMod 2), (∀ i, guess A (B i)) ∧ space B = learned A W

def LearnedSpace : Prop :=
  ∀ {r n m b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
    let W := tension (ZMod 2) a c
    Binary.codimSum (space A) W ≤ b →
    contains (space A ⊔ learned A W) (b + 12 * 2^b)

def Extension : Prop :=
  ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)), RecoverGraph.near (space A) b →
    ∃ B : Matrix (Fin b) (Fin n) (ZMod 2), (∀ i, guess A (B i)) ∧
      contains (space (enlarge A B)) (b + 12 * 2^b)

def ListCode : Prop :=
  ∀ (b : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin (r i+b)) (Fin (n i)) (ZMod 2)),
      SP E (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
      (∀ i j, space (A i) ≤ space (F i j) ∧ Binary.codimSum (space (A i)) (space (F i j)) ≤ b) ∧
      ∀ i, RecoverGraph.near (space (A i)) b →
        ∃ j, contains (space (F i j)) (b + 12 * 2^b)

end GroupOptimization.GeneralDeltaIP.Envelope

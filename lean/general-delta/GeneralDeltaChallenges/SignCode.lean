import GeneralDeltaChallenges.SignEquations
import GeneralDeltaChallenges.BinaryAffine

/-! # Decoding the answers to the pair tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def reply (S : Finset (Fin n)) (T : labels n) :=
  write S (BinaryCode.solution (equations S T))

def choose (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :=
  reply S (Test B S)

def results (T : labels n) :=
  Value.vec n fun a ↦ .vec n fun b ↦ .pair (.bit (decide (T a b 0))) (.bit (decide (T a b 1)))

def marks (S : Finset (Fin n)) := Value.vec n fun i ↦ .bit (decide (i ∈ S))

def Reply : Prop :=
  ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)),
    Signs S (choose B S) ∧ ((∃ x, Signs S x ∧ (stack B x).IsTotallyUnimodular) →
      (stack B (choose B S)).IsTotallyUnimodular)

def EquationsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Fin (n i))}
    {T : ∀ i, labels (n i)}, SP E (fun i ↦ marks (S i)) → SP E (fun i ↦ results (T i)) →
    SP E (fun i ↦ BinaryCode.matrix (equations (S i) (T i)))

def ReplyCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Fin (n i))}
    {T : ∀ i, labels (n i)}, SP E (fun i ↦ marks (S i)) → SP E (fun i ↦ results (T i)) →
    SP E (fun i ↦ .integerVector (reply (S i) (T i)))

def TrialCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)} (t : ZMod 2),
    SP E (fun i ↦ .integerMatrix (B i)) → SP E (fun i ↦ marks (S i)) →
    SP E (fun i ↦ .idx (a i).val) → SP E (fun i ↦ .idx (b i).val) →
    SP E (fun i ↦ .integerMatrix (trial (B i) (S i) (a i) (b i) t))

end GroupOptimization.GeneralDeltaIP.SignTable

import GeneralDeltaChallenges.Terminals

/-! # Ordered signed endpoints of three terminal rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

abbrev Path (t : ℕ) := Fin 3 → Option (Literal (Fin t))

def pin : Option (Literal (Fin t)) → Fin t → ℤ
  | none => 0
  | some l => unit l

def pathMatrix (p : Path t) : Trio t := Matrix.of fun i ↦ pin (p i)

structure Placed (B : Trio t) (p : Path t) : Prop where
  first : pin (p 0) - pin (p 1) = B 0
  second : pin (p 1) - pin (p 2) = B 1
  third : pin (p 0) - pin (p 2) = B 2
  same : ∀ {i j v a b}, p i = some (v,a) → p j = some (v,b) → a = b
  used : ∀ v, v ∈ active B ↔ ∃ i a, p i = some (v,a)
  edge : ∀ i j, i ≠ j → ∃ k, pin (p i) - pin (p j) = B k ∨ pin (p i) - pin (p j) = -B k

def Placement : Prop := ∀ {t : ℕ} (B : Trio t), Legal B → ∃ p, Placed B p

open GroupSFM GroupSFM.Machine

def PathCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {B : ∀ i, Trio (t i)},
    SP E (fun i ↦ .integerMatrix (B i)) → (∀ i, Legal (B i)) →
    ∃ p : ∀ i, Path (t i), SP E (fun i ↦ .integerMatrix (pathMatrix (p i))) ∧
      ∀ i, Placed (B i) (p i)

def PathList : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n t : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (n i * 3)) (Fin (t i)) ℤ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (A i)ᵀ) →
    (∀ i j, Legal (rows (A i) j)) →
    ∃ p : ∀ i, Fin (n i) → Path (t i),
      SP E (fun i ↦ .vec (n i) fun j ↦ .integerMatrix (pathMatrix (p i j))) ∧
      ∀ i j, Placed (rows (A i) j) (p i j)

end GroupOptimization.GeneralDeltaIP.Terminals

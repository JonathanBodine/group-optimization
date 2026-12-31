import GeneralDeltaChallenges.RegularCuts

/-! # Projections and sections kept on the original labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def upper (U : Space n) (S : Finset (Fin n)) : Space n := cutSum (↑S : Set (Fin n)) (project U (↑S)) ⊥

def lower (U : Space n) (S : Finset (Fin n)) : Space n := cutSum (↑S : Set (Fin n)) (sectionSpace U (↑S)) ⊥

def onSet (U : Space n) (S : Finset (Fin n)) := ∀ x ∈ U, ∀ i ∉ S, x i = 0

def same (U W : Space n) (S : Finset (Fin n)) :=
  upper U S = upper W S ∧ lower U S = lower W S

def clear (U : Space n) (S : Finset (Fin n)) :=
  Regular (upper U S) ∧ Regular (lower U S)

def cheap (U : Space n) (b : ℕ) (S : Finset (Fin n)) :=
  regularCost (upper U S) ≤ b ∨ regularCost (lower U S) ≤ b

def Shores : Prop :=
  ∀ {n : ℕ} (U : Space n) (S : Finset (Fin n)),
    onSet (upper U S) S ∧ onSet (lower U S) S ∧
    lower U S ≤ U ∧ lower U S ≤ upper U S ∧
    codimSum (lower U S) (upper U S) = order U S ∧
    (Regular U → clear U S)

def ShoreCost : Prop :=
  ∀ {n : ℕ} (U W : Space n) (S : Finset (Fin n)),
    codimSum (lower U S) (lower W S) + codimSum (upper U Sᶜ) (upper W Sᶜ) ≤ codimSum U W

def ShoreRestriction : Prop :=
  ∀ {n : ℕ} (U : Space n) (S T : Finset (Fin n)), T ⊆ S →
    upper (upper U S) T = upper U T ∧ lower (lower U S) T = lower U T

def Decrease : Prop :=
  ∀ {n b : ℕ} (U W : Space n) (S : Finset (Fin n)), Regular W → codimSum U W ≤ b+1 →
    ¬ same U W Sᶜ → ∀ T ⊆ S, cheap U b T

end GroupOptimization.GeneralDeltaIP.RecoverRegular

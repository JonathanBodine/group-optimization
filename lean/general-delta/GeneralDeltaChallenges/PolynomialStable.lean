import GeneralDeltaChallenges.PolynomialDeck
import GeneralDeltaChallenges.StableAnswer
import GeneralDeltaChallenges.BitPrograms

/-! # Optimization with a polynomial test on the chosen vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

inductive Checkable (g d : ℕ) {n : ℕ} (L : Finset (Fin n) → Prop) : Prop
  | test {H : Type} [AddCommGroup H] [Fintype H] (l : Finset (Fin n) → H) (a : H)
      (size : Fintype.card H ≤ g) (deg : PolyHit.Degree d l) (law : ∀ S, L S ↔ l S = a)

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
  (L : Finset (Fin n) → Prop) (w : Fin n → ℤ)

def accepts (Y : Finset (Fin n)) := Y ⊆ A ∧ Independent G Y ∧ L Y

def valid (a : Reply (Fin n)) := a.ok → accepts G A L a.chosen

def Answer (P : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → P Y → Labelled.succeeds w a Y

def optimal (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → Labelled.succeeds w a Y

def Finish : Prop :=
  ∀ {n m g d : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Finset (Fin n) → Prop)
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) (b : Reply (Fin n)),
    Checkable g d L → Finds g d G A w a →
    Answer G A L w (fun Y => ∃ j, Labelled.matchesPrice G A (a j) Y) b → optimal G A L w b

/-- A single procedure evaluates the predicate on arbitrary candidate sets. -/
def Tests {Ω : Type} {n : Ω → ℕ} (src : Ω → Value)
    (P : ∀ i, Finset (Fin (n i)) → Prop) :=
  BitData (fun i : Σ i, Finset (Fin (n i)) =>
    .pair (src i.1) ((Numbering.fin (n i.1)).bits i.2))
    (fun i => .bit (decide (P i.1 i.2)))

def SolveAt (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ},
    BitData src (fun i => input (G i) (A i) (w i)) → Tests src L →
    (∀ i, Checkable g d (L i)) → (∀ i, Pack (G i) (A i) r) →
    ∃ a : ∀ i, Reply (Fin (n i)), (∀ i, optimal (G i) (A i) (L i) (w i) (a i)) ∧
      BitData src (fun i => (a i).encode (Numbering.fin (n i)))

def Pricing : Prop := ∀ g d r : ℕ, SolveAt g d r

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial

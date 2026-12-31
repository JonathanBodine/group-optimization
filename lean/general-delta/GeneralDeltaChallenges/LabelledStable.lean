import GeneralDeltaChallenges.Proposals

/-! # The labelled stable-set pricing interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

structure Reply (V : Type) where
  ok : Prop
  chosen : Finset V

variable {V : Type} {m n : ℕ}

def Reply.encode (L : Numbering V) (a : Reply V) :=
  Value.pair (.bit (decide a.ok)) (L.bits a.chosen)

def failure (V : Type) : Reply V := ⟨False,∅⟩

def Above (w : V → ℤ) (a b : Reply V) :=
  b.ok → a.ok ∧ (∑ i ∈ b.chosen, w i) ≤ ∑ i ∈ a.chosen, w i

def First (w : V → ℤ) (v : Fin m → Reply V) (a : Reply V) :=
  (a.ok → ∃ j, v j = a) ∧ ∀ j, Above w a (v j)

def answers (L : Numbering V) (v : Fin m → Reply V) :=
  Value.vec m fun j ↦ (v j).encode L

namespace Labelled

variable (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)

def accepts (Y : Finset (Fin n)) := Y ⊆ A ∧ Independent G Y ∧ (∑ i ∈ Y, L.γ i) = L.r

def valid (a : Reply (Fin n)) := a.ok → accepts G A L a.chosen

def succeeds (w : Fin n → ℤ) (a : Reply (Fin n)) (Y : Finset (Fin n)) :=
  a.ok ∧ (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen, w i

def optimal (w : Fin n → ℤ) (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → succeeds w a Y

def request (w : Fin n → ℤ) := Value.pair (input G A w) L.input

def less (P : Finset (Fin n)) : Labelling.{0} n := { L with r := L.r - ∑ i ∈ P, L.γ i }

def extend (P : Finset (Fin n)) (a : Reply (Fin n)) : Reply (Fin n) :=
  ⟨a.ok,P ∪ a.chosen⟩

def At (g r : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
      (w : Fin n → ℤ), L.m ≤ g → Pack G A r →
      let x := request G A L w
      Runs q d e (Gain.cost x) x fun out ↦
        ∃ a, optimal G A L w a ∧ out = a.encode (Numbering.fin n)

end Labelled

def LabelledPricing : Prop := ∀ g r : ℕ, Labelled.At g r

end GroupOptimization.GeneralDeltaIP.Stable

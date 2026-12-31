import GeneralDeltaChallenges.RepairChart

/-! # Covering a finite family by prices on points -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

def load (A : I → Set P) (D : Finset I) (w : I → ℚ) (p : P) :=
  ∑ i ∈ D, if p ∈ A i then w i else 0

def mass [Fintype P] (c : P → ℚ) (S : Set P) := ∑ p, if p ∈ S then c p else 0

def Fractional [Fintype I] (A : I → Set P) (b : ℕ) :=
  ∀ w : I → ℚ, (∀ i, 0 ≤ w i) → ∀ t : ℚ, 0 ≤ t →
    (∀ p, load A univ w p ≤ t) → ∑ i, w i ≤ (b : ℚ) * t

def Prices : Prop :=
  ∀ {I P : Type} [Fintype I] [Fintype P] (A : I → Set P) (b : ℕ),
    Fractional A b → ∃ c : P → ℚ, (∀ p, 0 ≤ c p) ∧ (∑ p, c p) ≤ (b : ℚ) ∧
      ∀ i, 1 ≤ mass c (A i)

def MeetsAt (A : I → Set P) (L : I → Finset P) :=
  ∀ i j, (A i ∩ A j).Nonempty → (∃ p ∈ L i, p ∈ A j) ∨ ∃ p ∈ L j, p ∈ A i

def budget (A : I → Set P) (D : Finset I) (b : ℕ) :=
  ∀ E ⊆ D, (E : Set I).Pairwise (fun i j ↦ Disjoint (A i) (A j)) → E.card ≤ b

def neighborhood (A : I → Set P) (D : Finset I) (i : I) :=
  D.filter (fun j ↦ (A i ∩ A j).Nonempty)

def Light : Prop :=
  ∀ {I P : Type} (A : I → Set P) (L : I → Finset P) (k : ℕ),
    MeetsAt A L → (∀ i, (L i).card ≤ k) → ∀ (D : Finset I) (w : I → ℚ) (t : ℚ),
    D.Nonempty → (∀ i, 0 ≤ w i) → 0 ≤ t → (∀ p, load A D w p ≤ t) →
    ∃ i ∈ D, ∑ j ∈ neighborhood A D i, w j ≤ 2 * (k : ℚ) * t

def Weighted : Prop :=
  ∀ {I P : Type} [Fintype I] (A : I → Set P) (L : I → Finset P) (k b : ℕ),
    (∀ i, (A i).Nonempty) → MeetsAt A L → (∀ i, (L i).card ≤ k) →
    budget A univ b → Fractional A (2*k*b)

end GroupOptimization.GeneralDeltaIP.Piercing

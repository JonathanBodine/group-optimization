import GeneralDeltaChallenges.FlowPrivate

/-! # Lemma 6.4, step exchange and scalar root inequalities

`FlowPrivate.Menu.Exchange` is the sublist property with integral step
costs. A table for a finite set of states retains exactly the least
price for each key and gain pair. Projection means coordinate projection
of the entire integer kernel, which includes the three trace variables. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP
open scoped Classical

variable {X G : Type}

structure Family (X G : Type) where
  states : Finset X
  q : X → Triple
  h : X → G
  c : X → ℤ

/-- Exact minimum, including equality of the key-and-label domain. -/
structure Minimum (F : Family X G) (T : Menu G) : Prop where
  row : ∀ i, ∃ x ∈ F.states, T.q i = F.q x ∧ T.h i = F.h x ∧ T.c i = F.c x
  best : ∀ x ∈ F.states, ∃ i, T.q i = F.q x ∧ T.h i = F.h x ∧ T.c i ≤ F.c x

variable [AddCommGroup G]

def Realization (F : Family X G) : Prop := ∃ T : Menu G, Minimum F T ∧ T.Exchange

def projected {n r : ℕ} (A : Mat ℤ r n) (b : Fin r → ℤ) (lo hi : Fin n → ℤ)
    (π : Fin 3 → Fin n) (γ : (Fin n → ℤ) →+ G) (c : Fin n → ℤ) :
    Family (Fin n → ℤ) G :=
  ⟨(Icc lo hi).filter fun x ↦ A *ᵥ x = b,fun x ↦ x ∘ π,γ,(c ⬝ᵥ ·)⟩

def TURealization : Prop := ∀ {G : Type} [AddCommGroup G] {n r : ℕ}
    (A : Mat ℤ r n) (b : Fin r → ℤ) (lo hi : Fin n → ℤ)
    (π : Fin 3 → Fin n) (γ : (Fin n → ℤ) →+ G) (c : Fin n → ℤ),
    A.IsTotallyUnimodular →
    (∀ x ∈ (projected A b lo hi π γ c).states, x ∘ π ∈ W) →
    Realization (projected A b lo hi π γ c)

def root (u : Triple) : Prop := u ≠ 0 ∧ u ∈ UnitTransferOrZero

def Box (l u x : Triple) := x ∈ W ∧ l ≤ x ∧ x ≤ u

structure Costs (T : Menu G) (l u : Triple) (C : Triple → ℤ) : Prop where
  inBox : ∀ i, Box l u (T.q i)
  attains : ∀ x, Box l u x → ∃ i, T.q i = x ∧ T.c i = C x
  lower : ∀ i, C (T.q i) ≤ T.c i

def RootInequalities (l u : Triple) (C : Triple → ℤ) : Prop :=
  ∀ q a b : Triple, root a → root b → (a = b ∨ a ⬝ᵥ b = 1) →
    Box l u q → Box l u (q+a+b) →
    Box l u (q+a) ∧ Box l u (q+b) ∧ C (q+a) + C (q+b) ≤ C q + C (q+a+b)

def ScalarStructure : Prop := ∀ {G : Type} [AddCommGroup G] (T : Menu G),
  0 < T.size → T.Exchange →
  ∃ l u C, Costs T l u C ∧ RootInequalities l u C ∧ ∀ i, u i - l i ≤ T.size

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

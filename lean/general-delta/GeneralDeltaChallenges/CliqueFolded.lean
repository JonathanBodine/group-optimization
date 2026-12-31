import GeneralDeltaChallenges.CliqueVisible

/-! # A folded display with witnesses for the original specified subclique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}

structure Witnesses [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (P : Set E) (q : Edge n → E) (p : M → M) (r : Fin n → M) : Prop where
  distinct : Injective (p ∘ r)
  pins : ∀ x ∈ X, support x ⊆ P → collapse p (f x) = 0
  pair : ∀ e, ∃ x ∈ X, support x ⊆ insert (q e) P ∧
    f x = Relations.pair (r e.val.1) (r e.val.2)

def FoldWitness : Prop :=
  ∀ {E M : Type} [Fintype M] {n : ℕ} (A : Space E) (P : Set E)
    (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E)
    (p : M → M) (r : Fin n → M) (O : Set M),
    ClassModel A P tag f q p r → (∀ i, r i ∉ O) →
    Witnesses (fold A f O) f P q p r

structure Folded [Fintype E] [Fintype M] (U X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (P : Set E) (q : Edge n → E) (p : M → M) (r : Fin n → M)
    (L : Fin n → Set (M ⊕ E)) : Prop where
  duality : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g
  visible : Visible X t f g R Y
  labels : Witnesses X f P q p r
  away : ∀ i x, p x = p (r i) → x ∉ Y
  reps : ∀ i, r i ∈ R
  full : Full (stars (sees X t f R)) L
  ordinary : ∀ i x, Sum.inl x ∈ L i ↔ x ∈ R ∧ p x = p (r i)

def Folding : Prop :=
  ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E : Type} [Fintype E] {n : ℕ} (U : Space E) (q : Edge n → E) (P : Set E),
    N ≤ n → WithCap D U → Specified U q P → Display U (Set.range q) k l →
    ∃ (M : Type) (_ : Fintype M) (X : Space E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (R Y : Set M) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
      (L : Fin s → Set (M ⊕ E)), Y.ncard ≤ z ∧ Folded U X t f g R Y P (q ∘ onEdges a) p r L

end GroupOptimization.GeneralDeltaIP.Clique

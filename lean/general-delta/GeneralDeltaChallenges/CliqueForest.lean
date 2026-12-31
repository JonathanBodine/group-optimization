import GeneralDeltaChallenges.CliqueDoubles
import GeneralDeltaChallenges.CliqueSpanning

/-! # Pinning a common forest in three gain graphs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I : Type} {U : Space E} {k n l : ℕ}
    {a b : I → M} {d : Bits I} {C : Node n → Set M} {J : Set I}
    {q : Link n → I} {p : Bits M}

def Between (a b : I → M) (L R : Set M) (e : I) :=
  (a e ∈ L ∧ b e ∈ R) ∨ (b e ∈ L ∧ a e ∈ R)

def flag : Link n → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- The common shape of three branch models. Connectivity is stated
by testing binary functions on the internal edges. -/
structure Shape (a b : I → M) (C : Node n → Set M) (J : Set I) (q : Link n → I) : Prop where
  active : ∀ i, (C i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  within : ∀ e ∈ J, ∃ i, a e ∈ C i ∧ b e ∈ C i
  connected : ∀ y : Bits M, (∀ e ∈ J, y (a e) = y (b e)) →
    ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, y x = y z
  cross : ∀ j, Between a b (C (src j)) (C (dst j)) (q j)

structure Pattern (a b : I → M) (d : Bits I) (C : Node n → Set M) (J : Set I)
    (q : Link n → I) (p : Bits M) : Prop extends Shape a b C J q where
  zero : ∀ e ∈ J, d e = p (a e) + p (b e)
  values : ∀ j, d (q j) + p (a (q j)) + p (b (q j)) = flag j

structure Forest (a b : I → M) (J F : Set I) : Prop where
  sub : F ⊆ J
  free : ∀ d : Bits I, ∃ p : Bits M, ∀ e ∈ F, d e = p (a e) + p (b e)
  span : ∀ p : Bits M, (∀ e ∈ F, p (a e) = p (b e)) → ∀ e ∈ J, p (a e) = p (b e)

def FindForest : Prop :=
  ∀ {I M : Type} [Fintype I] [Fintype M] (a b : I → M) (J : Set I), ∃ F, Forest a b J F

def shifted (a b : I → M) (q : Link n → I) (h : I → Bits (Fin k)) (θ : M → Bits (Fin k))
    (j : Link n) := h (q j) + θ (a (q j)) + θ (b (q j))

def ContractForest : Prop :=
  ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ} (U : Space E)
    (a b : I → M) (h : I → Bits (Fin k)) (C : Node n → Set M) (J F : Set I)
    (q : Link n → I) (θ : M → Bits (Fin k)), GraphList U a b h → Shape a b C J q →
    Forest a b J F → (∀ e ∈ F, h e = θ (a e) + θ (b e)) →
    ∃ P, GraphList (center U P) src dst (shifted a b q h θ)

def SelectDoubles : Prop :=
  ∀ {E : Type} [Fintype E] {k n : ℕ} (U : Fin 3 → Space E)
    (h : Fin 3 → Link (3*n) → Bits (Fin k)),
    (∀ t, GraphList (U t) src dst (h t)) →
    (∀ i, ∃ t, h t (.inl (i,i)) ≠ h t (.inr i)) → ∃ t, Doubled (U t) k n

def TripleMinor : Prop :=
  ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ}
    (U : Fin 3 → Space E) (a b : I → M) (h : Fin 3 → I → Bits (Fin k))
    (β : Fin k) (d : Bits I) (C : Node (3*n) → Set M) (J : Set I)
    (q : Link (3*n) → I) (p : Bits M),
    (∀ t, GraphList (U t) a b (h t)) → (∀ e, ∑ t, h t e β = d e) →
    Pattern a b d C J q p → ∃ t P, Doubled (center (U t) P) k n

end GroupOptimization.GeneralDeltaIP.Clique

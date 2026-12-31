import GeneralDeltaChallenges.CliqueParentsRank

/-! # Terminal potentials and their interior projection -/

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
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype M]

def price (h : Hub Y k) (p : Bits M) (u : Bits (Fin k)) :=
  h.1 ⬝ᵥ (fun y ↦ p y.val) + h.2 ⬝ᵥ u

def scores (r₀ : Poles S F m → M) (p : Bits M) (u : Bits (Fin k)) :
    Bits (Poles S F m)
  | .inl s => p (r₀ (.inl s))
  | .inr (.inl h) => price h.val p u
  | .inr (.inr j) => p (r₀ (.inr (.inr j)))

/-- Forget the unprotected exterior coordinates of the routed space.
The interior and all terminal readings have exactly their old joint range. -/
def Retains [Fintype E] (X : Space E) (J : Set E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (r₀ : Poles S F m → M) (H : Relations.Rel E (Poles S F m)) :=
  ∀ (x : Bits E) (z : Bits (Poles S F m)),
    (∃ w ∈ H, Set.EqOn (phys E _ w) x J ∧ marks E _ w = z) ↔
    ∃ p u, Traced (center X Jᶜ) f g x p u ∧ scores r₀ p u = z

def PoleRank : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    ∀ H, Retains X (t ⁻¹' I) f g r₀ H →
      m ≤ finrank (ZMod 2) (H.map (marks E _))

def ExternalRead : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    0 < m → let J := t ⁻¹' I
    ∃ a c : Bits E → Poles S F m ⊕ M,
      (∀ x p u, Traced (center X J) f g x p u → Checks (center X J) a c x (scores r₀ p u) p) ∧
      ∀ (p : Bits M) (u : Bits (Fin k)) (v : Bits M), ∃ q : Bits M,
        scores r₀ q u = scores r₀ p u ∧
        (∀ x, Traced (center X Jᶜ) f g x p u → Traced (center X Jᶜ) f g x q u) ∧
        (∀ x, Traced (center X J) f g x q u ↔ Checks (center X J) a c x (scores r₀ p u) v)

def MakeSeam : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    0 < m → ∀ U H, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
    Retains X (t ⁻¹' I) f g r₀ H →
    ∃ a c : Bits E → Poles S F m ⊕ M, Seam U (t ⁻¹' I) (center X (t ⁻¹' I)) a c H

def PhysicalPoles : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    5 ≤ m → ∀ U, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
    ∃ (P : Set E) (H : Relations.Rel E (Poles S F m)) (q : Arc (Poles S F m) → E),
      Potentials (center U P) H q ∧ Retains X (t ⁻¹' I) f g r₀ H

end GroupOptimization.GeneralDeltaIP.Clique

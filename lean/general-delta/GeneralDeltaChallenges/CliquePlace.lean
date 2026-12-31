import GeneralDeltaChallenges.CliquePoles

/-! # Releasing the chosen physical columns, one folded component at a time -/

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

structure Placed (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (I : Set E) (S : Set (M ⊕ E))
    (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
    (r₁ : E → M) (i : E) (J : Set E) (slot : M → E) (aux : E) : Prop where
  inside : J ⊆ t ⁻¹' {i}
  clear : i ∈ I → J = ∅
  indep : ∀ x ∈ privateSpace X t i, support x ⊆ J → x = 0
  link : ∀ v ∈ upper (sees X t f R) I j₀ i, v ≠ r₁ i →
    slot v ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert (slot v) J ∧
      x (slot v) = 1 ∧ f x = pair (r₁ i) v ∧ g x = 0
  spoke : ∀ h : F, j₀ h = i →
    aux ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert aux J ∧
      x aux = 1 ∧ hub Y f g x = h.val ∧ Single R (r₀ (.inr (.inl h))) (f x)

def PlaceCell : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    ∀ (r₁ : E → M), RootChoice (upper (sees X t f R) I j₀) r₁ →
    ∀ i, ∃ J slot aux, Placed X t f g R Y I S F j₀ r₀ r₁ i J slot aux

def ReleasePoles : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    ∀ (r₁ : E → M), RootChoice (upper (sees X t f R) I j₀) r₁ →
    ∃ (J : Set E) (q : Wire (upper (sees X t f R) I j₀) r₁ → E) (a : F → E),
      Disjoint (J ∪ Set.range q ∪ Set.range a) (t ⁻¹' I) ∧
      (∀ x ∈ X, support x ⊆ J → x = 0) ∧
      ∀ x p u, Traced X f g x p u → (∀ e ∈ J, x e = 0) →
        (∀ z, x (q z) = p z.source + p z.target) ∧
        ∀ h, x (a h) = p (r₀ (.inr (.inl h))) + price h.val p u

end GroupOptimization.GeneralDeltaIP.Clique

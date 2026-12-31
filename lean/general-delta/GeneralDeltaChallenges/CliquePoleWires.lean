import GeneralDeltaChallenges.CliquePlace

/-! # Realizing the model by interior and crossing wires -/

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

/-- The private center of each used star is contracted to a neighbor.
Only the ordinary endpoints of wires are needed afterwards. -/
def ModelWires : Prop :=
  ∀ {M E V : Type} [Nonempty M] (T : E → Set M)
    (L : V → Set (M ⊕ E)) (r : V → M),
    Full (stars T) L → (∀ j, Sum.inl (r j) ∈ L j) →
    ∃ b : E → M, RootChoice T b ∧
      ∃ (J : Set (Wire T b)) (c : Arc V → Wire T b),
        (∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) ↔
          ∀ j x, Sum.inl x ∈ L j → p x = p (r j)) ∧
        ∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) →
          ∀ e, p (c e).source + p (c e).target = p (r e.val.1) + p (r e.val.2)

def SetPrices : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
    (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
    (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
    Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
    5 ≤ m → ∀ p u, ∃ p' : Bits M,
      Set.EqOn p p' Y ∧ Set.EqOn p p' (D ∩ R) ∧
      scores r₀ p' u = scores r₀ p u ∧
      ∀ j x, Sum.inl x ∈ L₀ j → p' x = scores r₀ p u j

end GroupOptimization.GeneralDeltaIP.Clique

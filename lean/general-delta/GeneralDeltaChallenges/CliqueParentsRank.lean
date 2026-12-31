import GeneralDeltaChallenges.CliqueLayout
import GeneralDeltaChallenges.CliqueSeam

/-! # A large complement for every proposed parent -/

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

def combined (t : E → E) (I : Set E) (e : E) : Option E :=
  if t e ∈ I then none else some (t e)

def PastingIndependent : Prop :=
  ∀ {E : Type} (X H : Space E) (t : E → E) (I : Set E), Independent X t →
    let J := t ⁻¹' I
    Independent (center H Jᶜ ⊔ center X J) (combined t I)

def ParentRanks : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {n N k b a m : ℕ}
    (U X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (P : Set E)
    (q : Edge N → E) (ι : Fin n ↪o Fin N) (p : M → M) (r : Fin n → M)
    (L : Fin n → Set (M ⊕ E)) (D : Set M) (I : Set E) (S : Set (M ⊕ E))
    (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
    (L₀ : Poles S F m → Set (M ⊕ E)),
    Folded U X t f g R Y P (q ∘ onEdges ι) p r L →
    Layout X t f g R Y D I S F j₀ r₀ L₀ →
    {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ a → limit b + a + 6 ≤ n →
    ∀ c, b+2 < edgeRank (q ⁻¹' (combined t I ⁻¹' {c}))ᶜ

end GroupOptimization.GeneralDeltaIP.Clique

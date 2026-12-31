import GeneralDeltaChallenges.CliqueSpokes
import GeneralDeltaChallenges.RouteReserve

/-! # Placing the interior, ordinary boundary and chosen spokes -/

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

abbrev Poles {Y : Set M} {k : ℕ} (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (m : ℕ) :=
  S ⊕ F ⊕ Fin m

def upper (T : E → Set M) (I : Set E) {H : Type} (q : H → E) (i : E) : Set M :=
  if i ∈ I ∪ Set.range q then ∅ else T i

structure Layout (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (D : Set M) (I : Set E) (S : Set (M ⊕ E))
    (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
    (L₀ : Poles S F m → Set (M ⊕ E)) : Prop where
  inside : ∀ i ∈ I, sees X t f R i ⊆ D
  live : ∀ i ∉ I, (sees X t f R i).Nonempty
  border : ∀ i ∉ I, ∀ v ∈ sees X t f R i, v ∈ D → Sum.inl v ∈ S
  boundary : ∀ s : S, s.val = Sum.inl (r₀ (.inl s))
  frequent : ∀ i ∉ I, ∀ h, Spoke X t f g R Y i h → h ∈ F
  selected : ∀ h : F, j₀ h ∉ I ∧ Spoke X t f g R Y (j₀ h) h.val ∧
    r₀ (.inr (.inl h)) ∈ sees X t f R (j₀ h)
  separate : Injective j₀
  full : Full (stars (upper (sees X t f R) I j₀)) L₀
  root : ∀ i, Sum.inl (r₀ i) ∈ L₀ i
  ordinary : ∀ i, r₀ i ∈ R
  spare : ∀ i : Fin m, r₀ (.inr (.inr i)) ∉ D

def Arrange : Prop :=
  ∀ d m : ℕ, 5 ≤ m → ∃ N : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {k n : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (L : Fin n → Set (M ⊕ E)),
    Fintype.card (Hub Y k) ≤ d → N ≤ n → Visible X t f g R Y →
    Full (stars (sees X t f R)) L →
    ∃ (D : Set M) (I : Set E) (S : Set (M ⊕ E)) (F : Set (Hub Y k))
      (j₀ : F → E) (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ Routing.markerBound d ∧
      Layout X t f g R Y D I S F j₀ r₀ L₀

end GroupOptimization.GeneralDeltaIP.Clique

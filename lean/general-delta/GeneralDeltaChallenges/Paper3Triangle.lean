import GeneralDeltaChallenges.TerminalResult
import GeneralDeltaChallenges.TerminalStage

/-!
# Modular binary cliques and triangle-cell decomposition (Lemma 3.9)

The column list in part (2) is its linear evaluation map on formal binary
sums of labels. Restricting to sums whose image belongs to the public
subspace Q gives the preimage of Q. Splitting this preimage over all
parents expresses that the parent spans modulo Q form a direct sum.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Module (finrank)
open Function Relations Terminal
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}

/-- Adjoin the public pairs. Repeated columns may be identified. -/
def enlarged (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) :=
  S ∪ {x | x ∈ Q ∧ ∃ a b : M, a ≠ b ∧ t x = pair a b}

def GraphicClique : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → lin S = ⊤ →
    (∀ X ⊆ enlarged S Q t,
      finrank (ZMod 2) ↥(lin X ⊓ lin (enlarged S Q t \ X)) ≤ 2 →
      lin X = ⊤ ∨ lin (enlarged S Q t \ X) = ⊤) →
    FullDrawing S Q t

/-- Extend the given public coordinates by new vertices. Each cell gets a
separate private summand, for which a copy of the label space suffices. -/
def TriangleCells : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
    (p : E → C) (F : Bits E →ₗ[ZMod 2] K)
    (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Clique.Independent (Q.comap F) p →
    (∀ a, ∀ S ⊆ p ⁻¹' {a}, Generated (((only S).map F ⊓ Q).map t)) →
    ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (c : E → J)
      (Φ : K →ₗ[ZMod 2] (Bits (M ⊕ V) × (J → Bits E))),
      Clique.Refines c p ∧ Set.InjOn Φ (↑(Q ⊔ LinearMap.range F) : Set K) ∧
      (∀ q ∈ Q, Φ q = (terminal M V (t q), 0)) ∧
      (∀ x, (Φ (F x)).1 ∈ even (M ⊕ V)) ∧
      (∀ i j, c i ≠ j → (Φ (F (Pi.single i 1))).2 j = 0) ∧
      ∀ j, ∃ W : Set (M ⊕ V), Nat.card W ≤ 3 ∧
        ∀ x, support x ⊆ c ⁻¹' {j} → (Φ (F x)).2 = 0 → support (Φ (F x)).1 ⊆ W

def ModularCliques : Prop := GraphicClique ∧ TriangleCells

end GroupOptimization.GeneralDeltaIP.Paper.S3

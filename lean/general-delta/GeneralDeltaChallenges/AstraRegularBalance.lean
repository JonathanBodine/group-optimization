import GeneralDeltaChallenges.Paper3Clique
import GeneralDeltaChallenges.CliqueRegion

/-! # Proposition 7.8. Balancing at the prescribed frame

A link of the frame graph is subdivided at its cell vertex. `Region` records
path closure, hence maximality once the block is two-connected. We give a
uniform finite version for every requested order s. In dual coordinates
the lifted row space is U ⊔ R and the hidden space is dual U / dual (U ⊔ R).
Its dimension is the distance from U to this join. Its intersection with
the pure gains is zero since a word in dual U annihilating R annihilates
the join. The gain ambient space has exactly j coordinates, allowing padding.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag Paper.S3 Signed
open Module (finrank)
open scoped Classical

def TwoConnected {V : Type} (G : Net V) (S : Set V) : Prop :=
  Signed.Connected G S ∧ ∀ v, Signed.Connected G (S \ {v})

def GainBalance : Prop :=
  ∀ k j : ℕ, ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {n : ℕ}
      (U A R : Space E) (e : Edge n → E) (P : Set E) (tag : E → C)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      N ≤ n → nonregularity U ≤ k → Specified U e P →
      Pair.Cells A tag f → dual R = A ⊓ LinearMap.ker f →
      distance U R ≤ j → Pair.Marked tag (Set.range e) l →
      ∃ (t : E → E) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
        (D Y₀ : Set E) (Y : Set M) (B : Set (M ⊕ E))
        (a : Fin s ↪o Fin n) (p : M → M) (v : Fin s → M)
        (Γ : Space (Fin j)) (d : Reading M j),
        Refines t tag ∧ SplitDisplay (U ⊔ R) (Set.range e) l t A R f g ∧
        distance U (U ⊔ R) ≤ j ∧
        D ⊆ Set.range e ∧ D.ncard = 3 ∧ Y₀ = Set.range e \ D ∧
        Set.range (e ∘ onEdges a) ⊆ Y₀ ∧ Y.ncard ≤ z ∧
        Region A (P ∪ D) t f (e ∘ onEdges a) p v Y B ∧
        TwoConnected (stars (boundary A t f)) B ∧ finrank (ZMod 2) Γ ≤ cliqueBound k ∧
        ∀ i, ∀ u ∈ publicPart B, ∀ w ∈ publicPart B, u ≠ w → ∀ x,
          Pair.Elementary (privateSpace A t i) x → f x = pair u w → g x + d (f x) ∈ Γ

end GroupOptimization.GeneralDeltaIP.Astra.Regular

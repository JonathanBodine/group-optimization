import GeneralDeltaChallenges.AstraRegularBalance
import GeneralDeltaChallenges.CliqueSpokes
import GeneralDeltaChallenges.RouteEnclose

/-! # Proposition 7.9. Hub localization

Uniform finite form. We only use the specified representatives of the
branches in the initial block. Pinned sums for these representatives
suffice to reconstruct the branches. A path-closed set is enough in place
of the block. A link has a subdivision vertex, a single-contact group a
pendant vertex, and null groups are isolated. We take one group per
visible component.

Spaces of private dependencies encode the private quotients, so all
public and hub readings are stated on those spaces. Equivalently,
extend each such map by zero on a cellwise complement. Hidden equations
are words modulo column dependencies. The exterior of the components
entirely on the small shore has zero private part and public support
there or in the hub. This expresses the hidden support without choosing
particular private complements.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag Paper.S3 Signed Routing
open Module (finrank)
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {n j : ℕ}

structure Pinned (A : Space E) (P Q : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (Y : Set M) (B : Set (M ⊕ E)) (r : Fin n → M) : Prop where
  reps : ∀ i, r i ∈ publicPart B
  distinct : ∀ i i', i ≠ i' → pair (r i) (r i') ∉ pinTrace A P f
  away : ∀ i x, pair x (r i) ∈ pinTrace A P f → x ∉ Y
  labels : ∀ e : Edge n, ∃ q ∈ Q, ∃ x ∈ A,
    support x ⊆ insert q P ∧ f x = pair (r e.val.1) (r e.val.2)

def survives (T : E → Set M) (t : E → E) (Q : Set E) (D : Set (M ⊕ E)) : Set E :=
  {i | (∃ e ∈ Q, t e = i) ∧ 2 ≤ (T i \ publicPart D).ncard}

def LocalHub (U : Space E) (Q : Set E) (j a s b : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (W H X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
    (R Y : Set M) (L : Fin s → Set (M ⊕ E)),
    distance U (W ⊓ dual H) ≤ b ∧ finrank (ZMod 2) H ≤ j ∧ Y.ncard ≤ a ∧
    dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g ∧ Visible X t f g R Y ∧
    (∀ i, ∀ u ∈ sees X t f R i, ∀ v ∈ sees X t f R i, u ≠ v →
      ∃ x, Pair.Elementary (privateSpace X t i) x ∧ f x = pair u v ∧ g x = 0) ∧
    (∀ i h, Spoke X t f g R Y i h → (sees X t f R i).ncard ≤ 2 ∧ (∑ y, h.1 y) = 1 ∧
      ∀ v ∈ sees X t f R i, ∃ x, Pair.Elementary (privateSpace X t i) x ∧
        hub Y f g x = h ∧ Single R v (f x)) ∧
    Full (stars (sees X t f R)) L ∧
    (∀ D B, Cut (stars (sees X t f R)) D B → Misses L D →
      s ≤ (D ∩ B).ncard + 3 * (survives (sees X t f R) t Q D).ncard + 1) ∧
    ∃ D B, Cut (stars (sees X t f R)) D B ∧ Misses L D ∧ (D ∩ B).ncard ≤ a ∧
      let I := {i | sees X t f R i ⊆ publicPart D}
      ∀ w ∈ H, (t ⁻¹' I)ᶜ.indicator w ∈ X ∧
        support (f ((t ⁻¹' I)ᶜ.indicator w)) ⊆ Y ∪ publicPart D

def HubLocalization : Prop :=
  ∀ k j z : ℕ, ∃ a : ℕ, ∀ s : ℕ, a ≤ s → 5 ≤ s → ∃ N : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (U A R : Space E) (P Q : Set E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
      (Y : Set M) (B : Set (M ⊕ E)) (r : Fin n → M),
      N ≤ n → nonregularity U ≤ k → distance U (U ⊔ R) ≤ j →
      SplitDisplay (U ⊔ R) ∅ 0 t A R f g →
      Y.ncard ≤ z → B ⊆ retained Y → Closed (stars (boundary A t f)) (retained Y) B →
      Pinned A P Q f Y B r →
      (∀ i, ∀ u ∈ publicPart B, ∀ w ∈ publicPart B, u ≠ w → ∀ x,
        Pair.Elementary (privateSpace A t i) x → f x = pair u w → g x = 0) →
      LocalHub U Q j a s (cliqueBound k + cliqueBound (k + 2 * cliqueBound k))

end GroupOptimization.GeneralDeltaIP.Astra.Regular

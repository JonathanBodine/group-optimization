import GeneralDeltaChallenges.MarkedGraph

/-!
# Balanced matchings of directed channels

Each channel may be used once on the first side and once on the last
side. The two sets of used channels must have the same multiplicities
at their vertices. We seek a bounded set of channels meeting every
valid matching with nonzero mark.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

structure Channels (C V A : Type) where
  first : A → C
  last : A → C
  vertex : C → V

def Channels.Valid {C V A : Type} (P : Channels C V A) (S : Finset A) : Prop :=
  Set.InjOn P.first S ∧ Set.InjOn P.last S ∧
    ∀ φ : V → ℤ, (∑ a ∈ S, φ (P.vertex (P.first a))) = ∑ a ∈ S, φ (P.vertex (P.last a))

def BalancedMatchings : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ k : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
      ∀ {C V A : Type} [Fintype C] [Fintype A] (P : Channels C V A) (tag : A → G × ZMod p),
        (∀ S, P.Valid S → (∑ a ∈ S, (tag a).1) = 0 → (∑ a ∈ S, (tag a).2) = 0) →
        ∃ X : Finset C, X.card ≤ k ∧ ∀ S, P.Valid S → (∑ a ∈ S, (tag a).2) ≠ 0 →
          ∃ a ∈ S, P.first a ∈ X ∨ P.last a ∈ X

end GroupOptimization.GeneralDeltaIP.Packing

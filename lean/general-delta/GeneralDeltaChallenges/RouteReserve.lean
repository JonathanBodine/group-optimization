import GeneralDeltaChallenges.RouteOffers

/-! # Reserving marked centers for the physical contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}
    {tag : K → V → Prop}

def Reserved (G : Net V) (S : Set V) (q : K → V) (t : ℕ) :=
  ∃ L : (S ⊕ K ⊕ Fin t) → Set V, Full G L ∧
    (∀ i, Disjoint (L i) (Set.range q)) ∧
    (∀ x : S, x.val ∈ L (.inl x)) ∧
    ∀ k, ∃ v ∈ L (.inr (.inl k)), v ∈ near G (q k)

def ShiftRoots : Prop :=
  ∀ {V K : Type} [Fintype V] [Fintype K] (G : Net V) (S : Set V) (q : K → V) (t : ℕ),
    Injective q → Disjoint S (Set.range q) →
    Routed G (S ∪ Set.range q) (S.ncard+Fintype.card K+t) → Reserved G S q t

def MarkRouting : Prop :=
  ∀ d t : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
    (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
    Fintype.card K ≤ d → N ≤ Fintype.card I →
    Full G C → Ordinary G R → Markers G R tag →
    ∃ (A B : Set V) (F : Set K) (q : F → V),
      Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
      {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
      (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
      (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
      Reserved (outside G A) (A ∩ B) q t

end GroupOptimization.GeneralDeltaIP.Routing

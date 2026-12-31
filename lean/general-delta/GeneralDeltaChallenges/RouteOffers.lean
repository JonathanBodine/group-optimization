import GeneralDeltaChallenges.RouteRare

/-! # Enclosing the neighbors of marked centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}
    {tag : K → V → Prop}

def Offered (G : Net V) (tag : K → V → Prop) (k : K) :=
  ⋃ v, ⋃ _ : tag k v, near G v

def Markers (G : Net V) (R : Set V) (tag : K → V → Prop) :=
  ∀ k v, tag k v → v ∉ R ∧ (near G v).ncard ≤ 2

def Saturate : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
    (A ∩ B).ncard + 1 < Fintype.card I →
    ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R ∧
      ∀ v ∉ R, near G v ⊆ X → v ∈ X

def Raise : Prop :=
  ∀ {V I K : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z R A B : Set V) (tag : K → V → Prop) (k : K) (r : ℕ),
    Full G C → Least G C Z A B → A ∩ B ⊆ R → Markers G R tag →
    3*r+(A ∩ B).ncard < Fintype.card I →
    Low (outside G A) (safe C A) {v | v ∉ A ∧ tag k v} r →
    Low G C (Offered G tag k) (3*r+(A ∩ B).ncard)

def markerBound (d : ℕ) := budget (3*d) (3*d)

def MarkSeparation : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
    (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
    Fintype.card K ≤ d → N ≤ Fintype.card I →
    Full G C → Ordinary G R → Markers G R tag →
    ∃ (A B : Set V) (F : Set K) (q : F → V),
      Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
      {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
      (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
      (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
      Full (outside G A) (safe C A) ∧
      Free (outside G A) (safe C A) ((A ∩ B) ∪ Set.range q)

end GroupOptimization.GeneralDeltaIP.Routing

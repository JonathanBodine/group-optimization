import GeneralDeltaChallenges.SurfaceOrder

/-! # Moving an annulus boundary to a tight separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

structure Landing (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (D K : Set V) (q : Fin (l+1) → V) : Prop where
  exact : Set.range q = K
  inj : Injective q
  shift : ∀ [Fintype E] {n : ℕ} (y : Fin (n+1) → V) (X L : Set E) (C : Set (Set E)),
    H ⊆ X → L ⊆ X → Disjoint (vertices a b L) D → Disjoint (Set.range y) (D ∪ K) →
    Band a b X p y C → (∀ S ∈ C, S ∩ X ⊆ L) → Band a b L q y C

def Arrive : Prop :=
  ∀ {E V : Type} [Fintype V] {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {D K : Set V} {L : K → Set V},
    Injective p → Set.range p ⊆ D ∪ K → Disjoint D K → K.ncard = l+1 →
    arms a b H p D K L →
    ∃ q : Fin (l+1) → V, Landing a b H p D K q

def Land : Prop :=
  ∀ {E V : Type} {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
    Injective p → Set.range p ⊆ D ∪ K → Disjoint D K → Trimmed p D K L u →
    (∀ i, Tied a b H (L i)) → ∀ (e : Fin (l+1) ≃ K), StrictMono (u ∘ e) →
    Landing a b H p D K (Subtype.val ∘ e)

end GroupOptimization.GeneralDeltaIP.Surface

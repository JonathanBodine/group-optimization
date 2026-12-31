import GeneralDeltaChallenges.SurfaceBand

/-! # Ordering the contacts of a vertex barrier -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def arms (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (D K : Set V) (L : K → Set V) :=
  Linkage.Connects (Terrace.sub a H) (Terrace.sub b H) D K (Set.range p) L

structure Trimmed (p : Fin (m+1) → V) (D K : Set V) (L : K → Set V)
    (u : K → Fin (m+1)) : Prop where
  dis : Pairwise (fun i j ↦ Disjoint (L i) (L j))
  ends : ∀ i, i.val ∈ L i
  small : ∀ i, L i ⊆ insert i.val D
  contact : ∀ i, p (u i) ∈ L i
  only : ∀ i j, p j ∈ L i → u i = j

def Trim : Prop :=
  ∀ {E V : Type} {m : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+1) → V}
    {D K : Set V} {L : K → Set V}, Injective p → arms a b H p D K L →
    ∃ T u, Trimmed p D K T u ∧ ∀ i, T i ⊆ L i ∧ Tied a b H (T i)

def Enumerate : Prop :=
  ∀ {V : Type} [Fintype V] {m l : ℕ} {p : Fin (m+1) → V}
    {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
    Trimmed p D K L u → K.ncard = l+1 →
    ∃ e : Fin (l+1) ≃ K, StrictMono (u ∘ e)

def roots (L : K → Set V) (a b : E → V) (H : Set E) :=
  {e | e ∈ H ∧ a e ≠ b e ∧ ∃ i, a e ∈ L i ∧ b e ∈ L i}

def Pull : Prop :=
  ∀ {E V : Type} {m : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+1) → V}
    {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
    Trimmed p D K L u → (∀ i, Tied a b H (L i)) →
    ∃ g, Identify a b (roots L a b H) g ∧ (∀ x ∉ D, g x = x) ∧
      (∀ i, ∀ x ∈ L i, g x = i.val) ∧ (∀ x, (∀ i, x ∉ L i) → g x = x)

end GroupOptimization.GeneralDeltaIP.Surface

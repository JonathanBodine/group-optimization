import GeneralDeltaChallenges.RuralRails
import GeneralDeltaChallenges.RuralShort

/-! # Removing path edges without introducing a cross -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def shed (a b : E → V) (H : Set E) (p : I → V) :=
  {e ∈ H | a e ∉ Set.range p ∨ b e ∉ Set.range p}

def RimCross (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V)
    (u v x y : V) :=
  ∃ S T, Disjoint S T ∧ Arc a b H A (Set.range p) u x S ∧
    Arc a b H A (Set.range p) v y T

def Outer : Prop :=
  ∀ {E V : Type} {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (m+2) → V) (w : Fin n → V),
    Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
    Injective (Fin.append p w) → Uncrossed a b H A (ring (p 0) (p (Fin.last (m+1))) w) →
    ∀ i j k l : Fin ((m+2)+n), i < j → j < k → k < l → m+2 ≤ k.val →
      let f := Fin.append p w
      ¬ RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l)

def Inner : Prop :=
  ∀ {E V : Type} {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (m+2) → V) (w : Fin n → V),
    Injective (Fin.append p w) → Set.range w ⊆ A →
    Feeds a b H (A \ Set.range p) (Set.range w) →
    ∀ i j k l : Fin ((m+2)+n), i < j → j < k → k < l → k.val < m+2 →
      let f := Fin.append p w
      RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l) →
      ∃ u v z S T, u < v ∧ v < z ∧ Fork a b H (A \ Set.range p) (Set.range w)
        (p u) (p v) (p z) S T

def Peel : Prop :=
  ∀ {E V : Type} [Fintype V] {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (m+2) → V) (w : Fin n → V),
    Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
    Injective (Fin.append p w) →
    let r := ring (p 0) (p (Fin.last (m+1))) w
    Four a b H A (Set.range r) → Uncrossed a b H A r →
    Feeds a b H (A \ Set.range p) (Set.range w) →
    Four a b (shed a b H p) A (Set.range (Fin.append p w)) ∧
      Uncrossed a b (shed a b H p) A (Fin.append p w)

end GroupOptimization.GeneralDeltaIP.Rural

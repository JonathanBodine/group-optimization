import GeneralDeltaChallenges.RuralStrip

/-! # Induction on the sum of the edge and rim counts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

structure Fit (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V) : Prop where
  inside : vertices a b H ⊆ A
  inj : Injective p
  rim : Set.range p ⊆ A
  four : Four a b H A (Set.range p)
  flat : Uncrossed a b H A p

structure Rules (a b : E → V) (P : ∀ {n : ℕ}, Set E → (Fin n → V) → Prop) : Prop where
  blank : ∀ {n} (p : Fin n → V), Injective p → P ∅ p
  extra : ∀ {n} (p : Fin n → V) (H : Set E) (e : E), e ∉ H →
    (a e = b e ∨ Adj a b H (a e) (b e)) → P H p → P (insert e H) p
  rotate : ∀ {n} (p : Fin (n+1) → V) (H : Set E) (i : Fin (n+1)),
    P H (rot p i) → P H p
  isolated : ∀ {n} (p : Fin n → V) (H : Set E) (s : V),
    s ∉ vertices a b H → s ∉ Set.range p → P H p → P H (Fin.cons s p)
  stitch : ∀ {m n} (p : Fin (m+2) → V) (w : Fin n → V)
    (H : Set E) (e : Fin (m+1) → E), Strip a b H p e → Injective (Fin.append p w) →
    P (shed a b H p) (Fin.append p w) → P H (ring (p 0) (p (Fin.last (m+1))) w)

def Remove : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin n → V), Fit a b H A p → ¬ simple a b H →
    ∃ e ∈ H, (a e = b e ∨ Adj a b (H \ {e}) (a e) (b e)) ∧
      Fit a b (H \ {e}) A p

def Drop : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin n → V) (s : V), Fit a b H A (Fin.cons s p) → s ∉ vertices a b H →
      s ∉ Set.range p ∧ Fit a b H (A \ {s}) p

def Choose : Prop :=
  ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (n+2) → V), Fit a b H A p → simple a b H → Set.range p ⊆ vertices a b H →
    ∃ (i : Fin (n+2)) (w : Fin n → V) (m : ℕ) (q : Fin (m+2) → V) (e : Fin (m+1) → E),
      rot p i = ring (q 0) (q (Fin.last (m+1))) w ∧ Strip a b H q e ∧
        Fit a b (shed a b H q) A (Fin.append q w)

def TwoEnds : Prop :=
  ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin n → V), Fit a b H A p → simple a b H → H.Nonempty → 2 ≤ n

def Induct : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
    (P : ∀ {n : ℕ}, Set E → (Fin n → V) → Prop), Rules a b @P →
    ∀ {n : ℕ} (H : Set E) (A : Set V) (p : Fin n → V), Fit a b H A p → P H p

end GroupOptimization.GeneralDeltaIP.Rural

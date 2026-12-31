import GeneralDeltaChallenges.TiersEdge

/-! # Reading the intermediate annuli at the chosen heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

structure Stack (a b : E → V) (H : Set E) (p : Fin (m+1) → V) (c d : E → F)
    (q : Fin (m+1) → F) (R A : ℕ → Set V) (l : ℕ) : Prop where
  chain : Chain (Set.range p) R A (l+1)
  pages : ∀ i, 0 < i → i ≤ l+1 → ∃ (k : ℕ) (v : Fin (k+1) → V) (g : Fin (k+1) → E)
    (s : Bits F), Set.range v = R i ∧ Page a b H p c d q v g s (A i)
  conn : ∀ i, 0 < i → i ≤ l+1 → Tied a b H (A i ∪ R i)

def Grade : Prop :=
  ∀ {E V F : Type} {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ},
    Stack a b H p c d q R A l → Height (Set.range p) R A (l+1) f → Rings.Graded a b H f

def Before : Prop :=
  ∀ {E V : Type} {l : ℕ} {a b : E → V} {H L : Set E}
    {P : Set V} {R A : ℕ → Set V} {f : V → ℕ}, Height P R A (l+1) f →
    L ⊆ H → ∀ i, 0 < i → i ≤ l →
    Rings.outerEdges a b L f i ⊆ H \ complete a b H (A i ∪ R i)

def RingData (a b : E → V) (H L : Set E) (R : ℕ → Set V) (l : ℕ) (f : V → ℕ) :=
  ∀ i, 0 < i → i ≤ l →
    (Rings.ring f i).Nonempty ∧ Tied a b L (Rings.ring f i) ∧
      ∀ j, i < j → j ≤ l → complete a b H (R i) ⊆ Rings.outerEdges a b L f j

def Intermediate : Prop :=
  ∀ {E V F : Type} {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
    Stack a b H p c d q R A l → Height (Set.range p) R A (l+1) f →
    split a b H S (A (l+1)) (R (l+1)) → RingData a b H (H \ S) R l f

def Caps : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype F] {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
    Witness a b H p c d q → Stack a b H p c d q R A l →
    Height (Set.range p) R A (l+1) f → split a b H S (A (l+1)) (R (l+1)) →
    ∀ n j, 0 < n → n ≤ j → j ≤ l →
    ∃ (k : ℕ) (y : Fin (k+1) → V), Set.range y = Rings.ring f j ∧
      Surface.Band a b (Rings.outerEdges a b (H \ S) f j) p y
        (Rings.seams a b (H \ S) f n j)

end GroupOptimization.GeneralDeltaIP.Tiers

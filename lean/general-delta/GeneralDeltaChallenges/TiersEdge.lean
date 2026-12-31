import GeneralDeltaChallenges.Tiers

/-! # Inner and outer edge classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

def inside (c d : E → F) (H : Set E) (t : Bits F) (e : Fin (n+1) → E) :=
  side c d H t 1 ∪ Set.range e

def split (a b : E → V) (H S : Set E) (A R : Set V) :=
  S ⊆ H ∧ fringe a b H A ⊆ S ∧ S ⊆ complete a b H (A ∪ R)

def Divide : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
    Page a b H p c d q y e t A →
    let S := inside c d H t e
    split a b H S A (Set.range y) ∧ H \ S = side c d H t 0

def Border : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {G : Scene E V}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
    Page G.a G.b G.graph p c d q y e t A → G.rim ⊆ Set.range p →
    Scenery.Divide G (inside c d G.graph t e) y (closed y A)ᶜ

def Band : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype F] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
    Witness a b H p c d q → Page a b H p c d q y e t A →
    ∀ {L : Set E} {C : Set (Set E)}, L ⊆ side c d H t 0 →
    (∀ B ∈ C, Surface.Seam c d (side c d H t 0) q (lip c d t e 0) B ∧ B ⊆ L) →
    Surface.Band a b L p y C

end GroupOptimization.GeneralDeltaIP.Tiers

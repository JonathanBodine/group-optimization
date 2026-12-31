import GeneralDeltaChallenges.InteriorLift

/-! # A spanning grid with possible chords in the cographic case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def contains (a z : E → V) (t : Vertex m → V) :=
  ∃ l : Edge m → E, Injective l ∧ ∀ e, join a z (l e) (t (left e)) (t (right e))

def Spanning (U : Space E) (m : ℕ) :=
  ∃ (a z : E → Vertex m), U = LinearMap.range (Clique.cuts a z) ∧ contains a z (id : Vertex m → Vertex m)

def Chords [Fintype E] (U : Space E) (m : ℕ) :=
  ∃ S : Set E, Spanning (dual (project U S)) m

def MaxPins : Prop :=
  ∀ {E V J : Type} [Fintype E] (a z : E → V) (t : J → V), Injective t →
    ∃ P : Set E, (∀ u : Bits J, ∃ w : Bits V, w ∘ t = u ∧ ∀ e ∈ P, w (a e) = w (z e)) ∧
      ∀ w : Bits V, w ∘ t = 0 → (∀ e ∈ P, w (a e) = w (z e)) → Clique.cuts a z w = 0

def Rooted : Prop :=
  ∀ {E V J : Type} [Fintype E] [Nonempty J] (a z : E → V) (t : J → V), Injective t →
    ∃ (P : Set E) (r : V → J), LeftInverse r t ∧ (∀ e ∈ P, r (a e) = r (z e)) ∧
      sectionSpace (LinearMap.range (Clique.cuts a z)) Pᶜ =
        LinearMap.range (Clique.cuts (r ∘ a ∘ Subtype.val) (r ∘ z ∘ Subtype.val))

def Drawing : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), Clique.Graphical U →
    HasMinor U (Grid.gradient (m+4)) →
    ∃ (S : Set E) (V : Type) (_ : Fintype V) (a z : S → V),
      sectionSpace U S = LinearMap.range (Clique.cuts a z) ∧ Draws a z m

def SpanDrawing : Prop :=
  ∀ {E V : Type} [Fintype E] (a z : E → V) (m : ℕ),
    Draws a z m → ∃ S : Set E, Spanning (sectionSpace (LinearMap.range (Clique.cuts a z)) S) m

def ChordsInside : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (m : ℕ),
    Chords (project U S) m → Chords U m

def Opposite : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), Clique.Graphical (dual U) →
    HasMinor U (Grid.gradient (m+5)) → Chords U m

end GroupOptimization.GeneralDeltaIP.Interior

import GeneralDeltaChallenges.InteriorDraw

/-! # Subdivisions by unpinning one edge at a time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def Units (U : Space E) (P : Set E) (f : I → E) :=
  ∀ e ∈ P, ∃ x ∈ U, Set.EqOn x (Pi.single e 1) P ∧
    (x ∘ f = 0 ∨ ∃ i, x ∘ f = Pi.single i 1)

def LiftUnit : Prop :=
  ∀ {E I V J : Type} [Fintype I] (a z : E → V) (P : Set E) (f : I → E) (q : V → J),
    (∀ e ∈ P, q (a e) = q (z e)) → ThinGraph (q ∘ a ∘ f) (q ∘ z ∘ f) →
    let U := LinearMap.range (Clique.cuts a z)
    project U P = ⊤ → Units U P f

def Series [Fintype E] [Fintype I] (U : Space E) (X : Space I) :=
  ∃ (S : Set E) (r : S → I), Surjective r ∧ dual (project U S) = copies (dual X) r

def SeriesOfUnits : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (f : I → E),
    Injective f → (∀ i, f i ∉ P) → Units U P f → Series U (pinRead U P f)

def Lift : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (m : ℕ) (X : Space I),
    Clique.Graphical U → HasMinor U (Grid.gradient (m+4)) → Flexible X m → Series U X

def SeriesInside : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (S : Set E) (X : Space I),
    Series (project U S) X → Series U X

end GroupOptimization.GeneralDeltaIP.Interior

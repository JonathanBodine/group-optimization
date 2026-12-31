import GeneralDeltaChallenges.BoxSelect
import GeneralDeltaChallenges.BoxRead
import GeneralDeltaChallenges.MosaicProjection

/-! # Subdivided grid patterns by projection alone, in a single polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

open Triangular

/-- Any simple subcubic edge selection in the square of side m is
available by projection. Subdivision is specified by nonempty series
classes, equivalently a surjection in the dual representation. -/
def Patterns [Fintype E] (U : Space E) (m : ℕ) :=
  ∀ {I : Type} [Fintype I] (X : Space I), Flexible X m → Series U X

def ChordPatterns : Prop :=
  ∀ p d m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    Chords U n → ¬ HasMinor (dual U) (Clique.gradient p) →
    Patterns U d ∨ HasMinor (dual U) (Prune.cone m)

def GraphicPatterns : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ),
    Clique.Graphical U → HasMinor U (Grid.gradient (m+4)) → Patterns U m

def ConePatterns : Prop :=
  ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    tau U ≤ k → HasMinor U (Prune.cone n) → Patterns U m

def EitherPatterns : Prop :=
  ∀ k p m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E), tau U ≤ k →
    ¬ HasMinor (dual U) (Clique.gradient p) → HasMinor U (Grid.gradient n) →
    Patterns U m ∨ Patterns (dual U) m

def CapPatterns : Prop :=
  ∀ D p m : ℕ, ∃ n, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ D → ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
    HasMinor (modTwo L) (Grid.gradient n) →
    Patterns (modTwo L) m ∨ Patterns (dual (modTwo L)) m

end GroupOptimization.GeneralDeltaIP.BoxGrid

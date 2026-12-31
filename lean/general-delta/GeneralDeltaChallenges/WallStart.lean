import GeneralDeltaChallenges.WallSteps
import GeneralDeltaChallenges.WallGeometry

/-! # Starting the two compressions on a specified exact binary wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Subdivision Grid Replication Interior

variable {E I V : Type} {U : Space E} {n m r p k D : ℕ} {e : Edge (2*r)}

open Device

variable {g : ℕ → ℕ} {L : Submodule ℚ (E → ℚ)} {h : ℕ} {M : Type} {W : Space M}

/-- Any sufficiently large wall can serve. The edit budget h can be
chosen before meeting the size request need h. -/
def AtWall (P : Pattern) :=
  ∀ D p g, Settings D p g → ∀ need : ℕ → ℕ, ∃ H r : ℕ,
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Test D p g L → WallOn (modTwo L) (r+2) →
        ∃ h ≤ H, ∃ (M : Type) (_ : Fintype M) (V W : Space M),
          Step (modTwo L) V h ∧ distance V W ≤ h ∧ P W (need h)

def DualTest : Prop :=
  ∀ {E : Type} [Fintype E] (D p : ℕ) (g : ℕ → ℕ) (L : Submodule ℚ (E → ℚ)),
    Test D p g L → Test D p g (dual L)

def DualStep : Prop :=
  ∀ {E M : Type} [Fintype E] (U : Space E) (W : Space M) (h : ℕ),
    Step (dual U) W h → Step U W h

def StartAtWall : Prop := ∀ P : Pattern, AtWall (@P) → Start (@P)

def FromWall : Prop := ∀ P : Pattern, AtWall (@P) → Finish (@P) → Clique.Excluded

end GroupOptimization.GeneralDeltaIP.Wall

import GeneralDeltaChallenges.Display
import GeneralDeltaChallenges.Trace

/-!
# Private coordinates and shared parameters in a rational cut

A panel represents one shore in the finite replacement argument of
c9bda9ed600fb6d0. Both the number of private rows and the type of labels
may change on replacement. The shared parameter count is fixed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Matrix Saturation

/-- Clearing by one odd integer realizes the specified binary word. -/
def OddLift {X : Type} (v : X → ℚ) (u : X → ZMod 2) : Prop :=
  ∃ d : ℤ, (d : ZMod 2) = 1 ∧ ∃ z : X → ℤ,
    (∀ i, (z i : ℚ) = (d : ℚ) * v i) ∧ ∀ i, (z i : ZMod 2) = u i

/-- The private chart and the cleared rows reading the shared parameters.
The private chart may use arbitrary rational entries. Only the shared
rows need an explicit odd lift here. -/
structure Panel (X : Type) (t : ℕ) where
  p : ℕ
  A : Matrix (Fin p) X ℚ
  B : Matrix (Fin t) X ℚ
  I : Fin p → X
  pivot : A.submatrix id I = 1
  clear : B.submatrix id I = 0
  side : Trace.Side (ZMod 2) X (Fin t)
  section_eq : side.privateSpace = modTwo (Display.space A)
  shared : ∀ i : Fin t, ∃ u ∈ side.space, side.trace u = Pi.single i 1 ∧ OddLift (B.row i) u

namespace Panel

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

/-- The exterior needs a coordinate basis after private clearing. -/
def Exterior : Prop := ∃ H : Fin t → X, P.B.submatrix id H = 1

def matrix : Matrix (Fin P.p ⊕ (Fin t ⊕ Fin Q.p)) (X ⊕ Y) ℚ :=
  Schur.block P.A P.B (fromRows Q.B Q.A)

def join : Submodule ℚ (X ⊕ Y → ℚ) := Display.space (P.matrix Q)

/-- The binary projections retain all parameters after recombination.
When the exterior supplies a pivot the rational display has a unit minor. -/
def Recombination : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} (P : Panel X t) (Q : Panel Y t),
    modTwo (P.join Q) = Trace.glue P.side Q.side ∧
      (Q.Exterior → 1 ∈ Schur.magnitudes (P.matrix Q))

end Panel

end GroupOptimization.GeneralDeltaIP

import GeneralDeltaChallenges.Pivot
import GeneralDeltaChallenges.Window
import GeneralDeltaIP.Lattice.Binary

/-!
# Reading a row window through a nonsingular pivot

The square quotient is taken at the pivot itself. Its order can be
larger than the content, but is bounded by the minor promise. The machine
needs only a numbered table for this square matrix and the selector.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix GroupSFM GroupOptimization.GeneralDeltaIP.Lattice TrimodularIP.Short

variable {I : Instance} {Δ : ℕ} (F : Data I)

/-- Read each column of the selector and translate the target by the lower corner. -/
def shifted (R : Labelling.{0} I.n) (ℓ : Fin I.m → ℤ) : Labelling.{0} I.m :=
  ⟨R.m, R.G, R.add, R.e, fun i ↦ IP.evaluate R.γ (F.P.col i),
    IP.evaluate R.γ (-(F.P *ᵥ ℓ))⟩

def decode (z : Fin I.m → ℤ) : Fin I.n → ℤ :=
  IP.Lattice.decode F.B (F.P *ᵥ z)

/-- Integer coefficients scaled by the absolute pivot determinant. -/
def cost (f : Fin I.n → ℤ) : Fin I.m → ℤ :=
  f ᵥ* (IP.Lattice.numerator F.B * F.P)

variable (R : Labelling.{0} I.n) (Q : Window.Query I Δ)

/-- The minimization problem on increments from the lower corner. -/
def box : Center.Data where
  p := I.m - I.n
  n := I.m
  L := F.shifted R Q.lower
  sys := ⟨F.H, -(F.H *ᵥ Q.lower), fun _ ↦ some 0, fun i ↦ some (Q.upper i - Q.lower i)⟩
  c := integers (-(F.cost Q.f))

def binary : Center.Data :=
  Bits.replicate (F.box R Q) (width Q.lower Q.upper)

end GroupOptimization.GeneralDeltaIP.Pivot.Data

import GroupOptimization.DeltaModularIP.Shared.Display.Clearing
import GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor
import GroupOptimization.DeltaModularIP.Shared.Trace.Foundations
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Packing

/-! # Restoring the distance bound from three-connected minors

A cut of order below
two either lowers the cap on both children or admits an exact compression.
The induction only spends a factor of two in the former case.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap

/-- Three-connectivity requires at least four labels. -/
def ThreeConnected {K ι : Type} [Field K] [Fintype ι] (L : Submodule K (ι → K)) : Prop :=
  4 ≤ Fintype.card ι ∧ ∀ S : Set ι,
    min 2 (min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι))) ≤ cutOrder L S


end GroupOptimization.DeltaModularIP.Shared

/-!
# Private coordinates and shared parameters in a rational cut

A panel represents one shore in the finite replacement argument.
Both the number of private rows and the type of labels
may change on replacement. The shared parameter count is fixed.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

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

end Panel

end GroupOptimization.DeltaModularIP.Shared

end

/-!
# Separating the large-clique and excluded-clique arguments

The no-device case of the pair-join bound and the clique cell theorem
can be replaced independently. The third input is the first
distance conclusion.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation Triangular

namespace Pair

/-- The special case without devices. -/
def JoinBound : Prop :=
  ∀ (k b : ℕ) (g : ℕ → ℕ), Monotone g → (∀ w, 0 < g w) → ∃ a : ℕ,
    ∀ {ι : Type} [Fintype ι] (U J : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
      tau U ≤ k → Minimum.Controlled U g → distance U J ≤ b → Join J S →
      g (2+2*b) < Nat.card S → g (2+2*b) < Nat.card ↥(Sᶜ : Set ι) →
      regularDistance U ≤ a

/-- A cell description of the dual of a small-codimension subspace.
The marks need only be numerous and distributed over the cells. -/
def Model {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (b l n : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
      (A W : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (Q : Set ι),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
      Marked tag Q l ∧ n ≤ Nat.card Q

end Pair

namespace Clique

/-- One coordinate for every unordered pair of distinct vertices. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def difference (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) where
  toFun x e := x e.val.1 - x e.val.2
  map_add' _ _ := by funext e; simp; abel
  map_smul' _ _ := by funext e; simp [mul_sub]

def gradient (n : ℕ) := LinearMap.range (difference n)

/-- The covering property used by the distance proof. The
parameter b can be enlarged, and the mark bound need only be constant.
The clique on n+1 vertices supplies at least n distinct marked labels. -/
def Covers : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b l N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      HasMinor (modTwo L) (gradient (n+1)) → Pair.Model (modTwo L) b l n

/-- The distance conclusion for spaces excluding a large clique in both
polarities. This does not ask for the additional common partition. -/
def Excluded : Prop :=
  ∀ (D p : ℕ) (g : ℕ → ℕ), 2 ≤ D → 5 ≤ p → Monotone g → (∀ w, 0 < g w) →
    ∃ a : ℕ, ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      Minimum.Controlled (modTwo L) g → ¬ HasMinor (modTwo L) (gradient p) →
      ¬ HasMinor (dual (modTwo L)) (gradient p) → d₂ L ≤ a

/-- The complementary case only requires a sufficiently large clique. -/
def Present : Prop :=
  ∀ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D → Monotone g → (∀ w, 0 < g w) →
    ∃ p a : ℕ, 5 ≤ p ∧
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      Minimum.Controlled (modTwo L) g → HasMinor (modTwo L) (gradient p) → d₂ L ≤ a

end Clique

end GroupOptimization.DeltaModularIP.Shared

/-! # Passing from flags to a cap-dependent bound -/


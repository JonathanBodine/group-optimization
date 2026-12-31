import GeneralDeltaChallenges.OddChart
import GeneralDeltaChallenges.Clique

/-! # Rational minors in a homogeneous two-star chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def stepMatrix (n : ℕ) (d f : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i ≤ j then d else f

abbrev Axis (n : ℕ) := Unit ⊕ Fin n

/-- The distinguished row and column meet at s. -/
def borderMatrix (n : ℕ) (s u v w d : ℚ) : Matrix (Axis n) (Axis n) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ _ ↦ u)
    (Matrix.of fun _ _ ↦ v) (Matrix.of fun i j ↦ if i = j then w else d)

def StepDet : Prop :=
  ∀ (n : ℕ) (d f : ℚ), (stepMatrix (n+1) d f).det = d * (d-f)^n

def BorderDet : Prop :=
  ∀ (n : ℕ) (s u v w d : ℚ), v ≠ 0 → w ≠ d →
    (borderMatrix (n+1) s u v w d).det =
      (w-d)^n * (s * (w-d) + (n+1 : ℚ) * (s*d-u*v))

def digit (x : ℚ) (y : ZMod 2) : Prop :=
  ∃ a b : ℤ, (b : ZMod 2) = 1 ∧ (a : ZMod 2) = y ∧ (a : ℚ) = (b : ℚ) * x

def palette (D : ℕ) : Finset ℚ :=
  (Finset.Icc (-(D : ℤ)) D ×ˢ Finset.Icc 1 D).image (fun z ↦ (z.1 : ℚ) / z.2)

def InPalette {α β : Type} (P : Finset ℚ) (M : Matrix α β ℚ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (i : γ → α) (j : γ → β),
    (M.submatrix i j).det ∈ P

def RationalChart : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) {D r : ℕ},
    rho L ≤ D → (J : Fin r → ι) → finrank ℚ L = r →
    (modTwo L).map (Replication.read (ZMod 2) J) = ⊤ →
    ∃ A : Matrix (Fin r) ι ℚ, InPalette (palette D) A ∧
      ∀ i, ∃ x ∈ modTwo L, (∀ j, x (J j) = if i = j then 1 else 0) ∧
        ∀ e, digit (A i e) (x e)

end GroupOptimization.GeneralDeltaIP.Clique

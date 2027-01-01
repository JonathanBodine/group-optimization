import GeneralDeltaChallenges.OddProgram
import GeneralDeltaChallenges.Paper2Metric
import Mathlib.Algebra.Field.ZMod

/-! # The prime-integral chart of Proposition 2.3(4) -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Matrix Saturation GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- Coordinate reduction of the saturated lattice. -/
def modP {ι : Type} (p : ℕ) (L : Submodule ℚ (ι → ℚ)) : Submodule (ZMod p) (ι → ZMod p) where
  carrier := {x | ∃ z ∈ integralPoints L, (fun i => (z i : ZMod p)) = x}
  zero_mem' := ⟨0, (integralPoints L).zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (integralPoints L).add_mem hx hy, by ext; simp⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨b • x, (integralPoints L).smul_mem b hx, by ext; simp⟩

namespace PrimeChart

variable {r n : ℕ}

def residue (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The matrix carries its maximum entry bit length. The prime is an integer
register, so the bound is polynomial in its bit length. -/
def input (H : Matrix (Fin r) (Fin n) ℤ) (p : ℕ) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.idx n) (.pair (.idx (Value.integerMatrix H).width)
      (.pair (.integerMatrix H) (.rat (p : ℚ)))))

def correct (H : Matrix (Fin r) (Fin n) ℤ) (p : ℕ) (z : Value) : Prop :=
  ∃ I : Fin r → Fin n,
    let A := OddPivot.chart H I
    z = .pair (OddPivot.indices I) (OddPivot.matrix A) ∧
    OddPivot.valid H I ∧ A.submatrix id I = 1 ∧
    (∀ i j, Nat.Coprime p (A i j).den) ∧
    Submodule.span (ZMod p) (Set.range (A.map (residue p)).row) = modP p (Cap.rowSpace H)

def Program : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (p : ℕ),
    LinearIndependent ℚ (overQ H).row → p.Prime →
    let v := input H p
    Runs q d e (v.words + v.width) v (correct H p)

end PrimeChart

/-- Proposition 2.3, including the binary-time algorithm. -/
def DualityAndCharts : Prop := MetricAndValuation ∧ PrimeChart.Program

end GroupOptimization.GeneralDeltaIP.Paper.S2

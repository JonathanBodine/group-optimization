import GeneralDeltaChallenges.AstraTerminals
import GeneralDeltaChallenges.Paper4Recovery

/-! # Lemmas 10.3 and 10.10. Exact pairs, and small charts with explicit fractions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open OddPivot Binary Cap Saturation

variable {r n m D : ℕ} {H : Mat ℤ r n} {I : Fin r → Fin n}


def ChartOutput (D : ℕ) (H : Mat ℤ r n) (z : Value) :=
  ∃ (I : Fin r → Fin n), Certified H I ∧
    let C := chart H I
    z = .pair (result H I)
       (.pair (.integerMatrix (C.map Rat.num)) (.integerMatrix (C.map (fun x ↦ (x.den : ℤ))))) ∧
    ∀ i j, (C i j).num.natAbs ≤ D ∧ 1 ≤ (C i j).den ∧ (C i j).den ≤ D ∧
      (C i j).num / ((C i j).den : ℚ) = C i j

def SmallCharts : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Mat ℤ r n), LinearIndependent ℚ (overQ H).row →
    rho (Cap.rowSpace H) ≤ D →
    Runs q d e (r+n) (RecoverRegular.capSource H) (ChartOutput D H)

def OneCharts : Prop :=
  ∀ {r n : ℕ} (H : Mat ℤ r n), LinearIndependent ℚ (overQ H).row →
    let L := Cap.rowSpace H
    ((rho L = 1) ↔ ∃ I, valid H I ∧ (chart H I).IsTotallyUnimodular) ∧
    ((rho L = 1) ↔ ∀ I, valid H I → (chart H I).IsTotallyUnimodular) ∧
    (rho L = 1 → ∀ I, valid H I → ∃ T : Mat ℤ r n,
      T.IsTotallyUnimodular ∧ overQ T = chart H I ∧ Binary.rowSpace T = modTwo L ∧
      ∀ z ∈ integralPoints L, z = (z ∘ I) ᵥ* T)

def OneMinors : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (X : Set E) [Fintype X],
    rho L = 1 → rho (project L X) = 1 ∧ rho (sectionSpace L X) = 1 ∧
    modTwo (project L X) = project (modTwo L) X ∧
    modTwo (sectionSpace L X) = sectionSpace (modTwo L) X

def ExactDecision : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n r m : ℕ} (H : Mat ℤ r n) (T : Mat ℤ m n),
    T.IsTotallyUnimodular →
    Runs q d e (n+r+m) (signData H T) (fun y ↦ y =
      .bit (decide (rho (Cap.rowSpace H) = 1 ∧ modTwo (Cap.rowSpace H) = Binary.rowSpace T)))

def CapOneFacts : Prop := OneCharts ∧ OneMinors ∧ ExactDecision

end GroupOptimization.GeneralDeltaIP.Astra.Approx

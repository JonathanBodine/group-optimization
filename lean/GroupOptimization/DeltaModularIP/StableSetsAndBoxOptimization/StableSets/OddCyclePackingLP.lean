import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.PackingCertificateHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof

/-- Equation (15.2) (Odd-cycle packing linear program). For every finite simple graph
with positive weights saturated by edge masses, a feasible packing attains θ.
This holds for any number of vertex-disjoint odd cycles. -/
theorem oddCyclePackingLP {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n → ℤ)
    (ω : Fin n → IP.Fractions n) (hω : Saturates H w ω) :
    IsGreatest {a | ∃ P : Packing H ℝ, P.Feasible w ∧ P.total = a} (θ H w) := by
  obtain ⟨P, _, hP, _, hp, he⟩ := oddCyclePackingLP_aux_Proof.oddCyclePackingLP_aux_optimum H hω
  have top := oddCyclePackingLP_aux_Proof.oddCyclePackingLP_aux_sharp hp hP he
  unfold θ
  rw [top.csSup_eq]
  exact top

end GroupOptimization.DeltaModularIP.StableBox
end

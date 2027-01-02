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

/-- Equation (15.1) (Packing certificate). Under the extra hypotheses of Theorem 15.2,
every maximum-weight stable set S admits a packing on at most |V(H)| edges and odd cycles
in total that attains the maximum odd-cycle mass θ and satisfies w(V(H)) − 2w(S) ≤ 16qθ. -/
theorem packingCertificate {n : ℕ} (q : ℕ) (hq : 1 ≤ q) (H : SimpleGraph (Fin n))
    (w : Fin n → ℤ) (ω : Fin n → IP.Fractions n) (S : Finset (Fin n))
    (hH : OddPackingAtMost H q) (hω : Saturates H w ω) (hS : MaximumStable H w S) :
    ∃ P : Packing H ℚ, Certificate q w S P := by
  obtain ⟨P, _, hp, size, cover, eq⟩ := oddCyclePackingLP_aux_optimum H hω
  have optimal : (P.total : ℝ) = θ H w := (oddCyclePackingLP_aux_sharp cover hp eq).csSup_eq.symm
  refine ⟨P, hp, size, optimal, ?_⟩
  rw [eq]
  exact stableSetGap_aux_dual hH hω hS cover

end GroupOptimization.DeltaModularIP.StableBox
end

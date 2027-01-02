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

/-- Claim 15.A (Gap bound by carving). In the proof of Theorem 15.2, w is positive
and saturated by ω, S has weight α_w(H), and θ is the optimum in (15.2).
The gap is at most 16q₁θ when the odd-cycle packing number is at most q₁. -/
theorem stableSetGap {n : ℕ} (q₁ : ℕ) (H : SimpleGraph (Fin n)) (w : Fin n → ℤ)
    (ω : Fin n → IP.Fractions n) (S : Finset (Fin n)) (hH : OddPackingAtMost H q₁)
    (hω : Saturates H w ω) (hS : MaximumStable H w S) :
    (∑ i, (w i : ℝ)) - 2 * weight w S ≤ 16 * q₁ * θ H w := by
  obtain ⟨P, _, hp, _, cover, eq⟩ := oddCyclePackingLP_aux_optimum H hω
  have top := oddCyclePackingLP_aux_sharp cover hp eq
  have bound := stableSetGap_aux_dual hH hω hS cover
  unfold θ
  rw [top.csSup_eq, eq]
  exact_mod_cast bound

end GroupOptimization.DeltaModularIP.StableBox
end

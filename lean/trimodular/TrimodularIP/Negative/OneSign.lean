import TrimodularIP.Negative.Pure

/-!
# Lemma 9.2 (lem:onesign)

A cover computed for the position cone prices every charged packing,
including arbitrary repeated rays and terms with zero coefficient.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Sites Representatives Finset Function Negative
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {z : Fin n → ℝ}
  {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} [Fintype ι]

theorem Packing.price_cover [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ}
    (hp : Packing D z r w) (hc : ∀ i, 0 < w i → Charged γ (r i))
    (hM : MassRows D F γ) {j : κ} {h : ι → ℤ}
    (he : ∀ x, realVec h ⬝ᵥ (realMat D *ᵥ x) = gain F j x)
    {b : ι → ℝ} (hb : 0 ≤ b) (hcov : Covers (columns D) 3 h b 1) :
    ∑ i, w i ≤ b ⬝ᵥ (realMat D *ᵥ z) := by
  apply le_trans _ (dotProduct_le_dotProduct_of_nonneg_left hp.below hb)
  rw [positions_displacement,dotProduct_sum]
  apply sum_le_sum
  intro i _
  rw [dotProduct_smul,smul_eq_mul,← realVec_mulVec]
  rcases (show 0 ≤ w i from hp.nonneg i).eq_or_lt with hz|hz
  · simp [← hz]
  have hr := hp.rays i hz
  apply le_mul_of_one_le_right hz.le
  exact hcov _ hr.1 hr.2 ((residues hM he _).1.mpr (hc i hz))

/-- The reduction with the negative bound supplied independently. -/
theorem reduction_of_negative (hsplit : RepresentativeFromSplit)
    (hsw : ColoringSwitchMarks) (hneg : NegativeGains) : ReductionToNonnegativeGains := by
  intro hpos
  obtain ⟨Bp,hp⟩ := hpos
  obtain ⟨Bn,hn⟩ := hneg
  refine ⟨2340 * Negative.limit (2 + max Bp Bn) 30, ?_⟩
  intro ι κ _ _ n D F γ L z hM τ _ r w hpack hc
  obtain ⟨j⟩ := hM.rows.loose
  obtain ⟨h,he⟩ := gain_row hM.rows j
  have hv := UnitSpace.of_columns hM.rows.tu
  let _ : Finite (Dir (columns D)) := Dir.finite hv
  let _ := Fintype.ofFinite (Dir (columns D))
  have hx : 0 ≤ realMat D *ᵥ z := fun i ↦ (hM.feasible.1 i).1
  have hb := signed_bound hM.rows j he
  have hpure := pure_cap hM he (Bp := Bp) (Bn := Bn)
    (hp D F γ L z hM j) (hn D F γ L z hM j)
  have hsmall := hpure.induction hsw hv hx hb 30
  obtain ⟨b,hb',hcost,hcov⟩ := cover hsplit hv hb ⟨z,rfl⟩ hx hsmall
  exact (hpack.price_cover hc hM.rows he hb' hcov).trans hcost

/-- Lemma 9.2, using the negative-gain theorem proved in §9.1. -/
theorem reductionToNonnegativeGains (hI : IntegralDecompositions)
    (hsw : ColoringSwitchMarks) (hsplit : RepresentativeFromSplit) :
    ReductionToNonnegativeGains :=
  reduction_of_negative hsplit hsw (negativeGains hI hsw)

/-- All that is left of the sign reduction when using §10. -/
theorem weightOfChargedCircuits_of_positive (hI : IntegralDecompositions)
    (hsw : ColoringSwitchMarks) (hsplit : RepresentativeFromSplit) (hpos : PositiveGains) :
    WeightOfChargedCircuits :=
  weightOfChargedCircuits_of_onesign (reductionToNonnegativeGains hI hsw hsplit) hpos

end GroupOptimization.TrimodularIP

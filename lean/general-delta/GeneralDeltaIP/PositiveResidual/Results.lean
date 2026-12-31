import GeneralDeltaChallenges.PositiveResidual
import GroupOptimization.GroupConstrainedIP.Lemmas.SignedPrice
import GroupOptimization.Circuits.Decomposition

/-! # One-sided residuals on the nonnegative cone

Apply the integral signed-box residual theorem of Paper II to the
all-ones upper bound. The price and its residual agree on all real
kernel vectors by decomposition into integral circuit directions.
Only the positive entries of the residual need to be pinned.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Circuits GroupConstrainedIP

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {c u : Fin N → ℤ}

private theorem agree (he : ∀ z, T *ᵥ z = 0 → c ⬝ᵥ z = u ⬝ᵥ z)
    {x : Fin N → ℝ} (hx : realMatrix T *ᵥ x = 0) : realGain c ⬝ᵥ x = realGain u ⬝ᵥ x := by
  have terms (l : List (Term (Fin N))) (ker : ∀ t ∈ l, T *ᵥ t.dir = 0) :
      realGain c ⬝ᵥ total l = realGain u ⬝ᵥ total l := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have eq : realGain c ⬝ᵥ realVec t.dir = realGain u ⬝ᵥ realVec t.dir := by
        simpa [realGain, realVec, dotProduct] using
          congrArg (Int.cast (R := ℝ)) (he _ (ker t List.mem_cons_self))
      rw [total_cons, dotProduct_add, dotProduct_add, Term.value, dotProduct_smul,
        dotProduct_smul, eq, ih (fun s hs ↦ ker s (List.mem_cons_of_mem _ hs))]
  obtain ⟨l, hl⟩ := decomposition (stable_null T) (show x ∈ null T from hx)
  rw [← hl.sum]
  exact terms l fun t ht ↦ mem_null.mp (hl.terms t ht).2.1.elementary.mem

theorem positiveResidual : PositiveResidual := by
  intro N h T tu c K small
  have box (z : Fin N → ℤ) (ker : T *ᵥ z = 0) (hz : Ports.Within z 1) :
      c ⬝ᵥ z ≤ (K : ℤ) := by
    have bound (i) : 0 ≤ realGain z i ∧ realGain z i ≤ 1 := by
      have hi : 0 ≤ z i ∧ z i ≤ 1 := by simpa using hz i
      unfold realGain
      exact_mod_cast hi
    have eq : realMatrix T *ᵥ realGain z = 0 := mem_null.mpr ker
    have h := small _ bound eq
    apply (Int.cast_le (R := ℝ)).mp
    simpa [realGain, dotProduct] using h
  obtain ⟨u, he, hu⟩ := Stages.residual tu box
  refine ⟨Stages.positive 1 u, ?_, ?_⟩
  · simpa [Stages.weight] using Stages.positive_le 1 u hu
  intro x nn ker miss
  rw [agree he ker]
  apply sum_nonpos
  intro i _
  by_cases pos : 0 < u i
  · rw [miss i (mem_filter.mpr ⟨mem_univ _, by simpa using pos⟩), mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (not_lt.mp pos)) (nn i)

end GroupOptimization.GeneralDeltaIP.Gain

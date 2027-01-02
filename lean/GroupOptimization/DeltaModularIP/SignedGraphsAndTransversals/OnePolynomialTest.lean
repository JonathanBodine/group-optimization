import Challenges.DeltaModularIP.Shared.Blocks
import Challenges.DeltaModularIP.Shared.Flows
import Challenges.DeltaModularIP.Shared.PackingGains
import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Tensors
import Challenges.DeltaModularIP.Shared.Words
import GroupOptimization.DeltaModularIP.Shared.ChartReach
import GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open private lowMembershipTest from GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube

/-- Lemma 14.2 (One polynomial test). If a polynomial over a field is nonzero at the empty
set and vanishes on every positive set, its degree bounds the transversal number.
A polynomial over 𝔽ₚ of degree at most d that vanishes at the empty set and is nonzero
on every positive set gives the bound (p−1)d. -/
theorem onePolynomialTest {E : Type} [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (h : PositiveSets L 𝔉) :
    (∀ {K : Type} [Field K] (P : MvPolynomial E K), test P ∅ ≠ 0 →
      (∀ S ∈ L, 0 < 𝔉 S → test P S = 0) → τ L 𝔉 ≤ P.totalDegree) ∧
    (∀ (p d : ℕ), p.Prime → ∀ f : MvPolynomial E (ZMod p),
      test f ∅ = 0 → f.totalDegree ≤ d → (∀ S ∈ L, test f S = 0 → 𝔉 S ≤ 0) →
      τ L 𝔉 ≤ (p - 1) * d) := by
  obtain ⟨ringL,emptyL,sm,_⟩ := h
  have single {K : Type} [Field K] (P : MvPolynomial E K) (h₀ : test P ∅ ≠ 0)
      (hv : ∀ S ∈ L, 0 < 𝔉 S → test P S = 0) : τ L 𝔉 ≤ P.totalDegree := by
    obtain ⟨T, ht, hmeet⟩ := (lowMembershipTest L P).transversal
      ringL.closed emptyL sm.reward h₀ hv
    exact le_trans (Nat.sInf_le (s := {k | ∃ A : Finset E, A.card = k ∧ Positive.Meets L 𝔉 A})
      (show T.card ∈ _ from ⟨T, rfl, hmeet⟩)) ht
  refine ⟨@single, ?_⟩
  intro p d hp f hf hd hv
  let _ : Fact p.Prime := ⟨hp⟩
  have evalTest (S : Finset E) :
      test (1 - f ^ (p - 1)) S = 1 - test f S ^ (p - 1) := by
    simp only [test, map_sub, map_one, map_pow]
  refine (single (1 - f ^ (p - 1)) ?_ ?_).trans ?_
  · rw [evalTest, hf, zero_pow (by have := hp.one_lt; omega), sub_zero]
    exact one_ne_zero
  · intro S hS hpos
    have hn : test f S ≠ 0 := fun he ↦ hpos.not_ge (hv S hS he)
    rw [evalTest, ZMod.pow_card_sub_one_eq_one hn, sub_self]
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hd)

end GroupOptimization.DeltaModularIP
end

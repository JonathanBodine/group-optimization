import Challenges.DeltaModularIP.Shared.Blocks
import Challenges.DeltaModularIP.Shared.Flows
import Challenges.DeltaModularIP.Shared.PackingGains
import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Words
import GroupOptimization.DeltaModularIP.Shared.ChartReach
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum
import GroupOptimization.DeltaModularIP.TransversalTheorem
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open private lowMembershipTest from GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube

/-- Theorem 14.1 (Transversals for polynomial tests). If every positive set
fails some test but the empty set passes them all, the primes and degrees alone
bound the minimum size of a transversal. -/
theorem transversalsForPolynomialTests {r : ℕ} (p d : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hdistinct : Function.Injective p) :
    ∃ b : ℕ, ∀ {E : Type} [Fintype E] [DecidableEq E] (L : Finset (Finset E))
      (𝔉 : Finset E → ℝ) (P : ∀ i, MvPolynomial E (ZMod (p i))),
      PositiveSets L 𝔉 → (∀ i, (P i).totalDegree ≤ d i ∧ test (P i) ∅ ≠ 0) →
      (∀ S ∈ L, 0 < 𝔉 S → ∃ i, test (P i) S = 0) → τ L 𝔉 ≤ b := by
  classical
  cases r with
  | zero =>
    refine ⟨0, ?_⟩
    intro E _ _ L 𝔉 P _ _ hv
    apply Nat.sInf_le
    refine ⟨∅, rfl, ?_⟩
    intro S hS hpos
    obtain ⟨i, _⟩ := hv S hS hpos
    exact Fin.elim0 i
  | succ n =>
    let params : Transversal.Parameters :=
      ⟨p 0, n, fun i ↦ p i.succ, fun i ↦ d i.succ, hp 0, fun i ↦ hp _,
        fun _ _ h ↦ Fin.succ_injective _ (hdistinct h),
        fun i h ↦ Fin.succ_ne_zero i (hdistinct h)⟩
    obtain ⟨b, hb⟩ := primaryTest params ((p 0 - 1) * d 0)
    refine ⟨b, ?_⟩
    intro E _ _ L 𝔉 P hL hP hv
    let _ : Fact (p 0).Prime := ⟨hp 0⟩
    let a := 1 - P 0 ^ (p 0 - 1)
    have ha : a.totalDegree ≤ (p 0 - 1) * d 0 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hP 0).1)))
    obtain ⟨w, hw, ew⟩ := (Shared.PolyHit.degree_of_low
      (lowMembershipTest Finset.univ a)).weaken ha
    have secondary (i : Fin n) :
        Shared.PolyHit.Degree (d i.succ) (test (P i.succ)) := by
      let _ : Fact (p i.succ).Prime := ⟨hp _⟩
      exact (Shared.PolyHit.degree_of_low
        (lowMembershipTest Finset.univ _)).weaken (hP i.succ).1
    unfold Shared.PolyHit.Degree at secondary
    choose W hW eW using secondary
    let D : Transversal.TestData E params := ⟨L, 𝔉, w, W⟩
    have he (S : Finset E) : Transversal.value D.a S = 1 - test (P 0) S ^ (p 0 - 1) := by
      change Shared.PolyHit.evaluate w S = _
      rw [← ew]
      simp only [a, test, map_sub, map_one, map_pow]
    obtain ⟨ringL,emptyL,sm,zero⟩ := hL
    refine hb E D ⟨⟨ringL,emptyL,sm,zero⟩, hw, hW, ?_, ?_, ?_⟩
    · exact fun i ↦ ne_of_eq_of_ne (eW i ∅).symm (hP i.succ).2
    · rw [he, ZMod.pow_card_sub_one_eq_one (hP 0).2, sub_self]
    · intro S hS hpos hpass
      obtain ⟨i, hi⟩ := hv S hS hpos
      cases i using Fin.cases with
      | zero =>
        rw [he, hi, zero_pow (by have := (hp 0).one_lt; omega), sub_zero]
      | succ i => exact (hpass i ((eW i S).symm.trans hi)).elim

end GroupOptimization.DeltaModularIP
end

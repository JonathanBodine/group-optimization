import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.InterpolationFromSplittingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

private theorem interpolationFromSplitting_aux_min {j : ℕ} (a : Fin j → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (p : Fin j → ℝ) :
    ∃ i, p i ≤ ∑ i, a i * p i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ p (by
    by_contra! he
    simp [he] at hs)
  refine ⟨i, ?_⟩
  calc
    p i = ∑ b, a b * p i := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hi b hb) (ha b)

/-- Lemma 17.6 (Interpolation from bounded splitting). For the specified modulus
M B̂, every mixture with mean level t admits a labelled point of level exactly t
whose price is at most the mean. No total unimodularity is assumed. -/
theorem interpolationFromSplitting {n m k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) (hB : SplittingBound (kerZ T) F B) (γ : (Fin n → ℤ) →+ G)
    (M : ℕ) (hM : 2 * (k + 1) ≤ M) (l u : Fin n → ℤ) (b : Fin m → ℤ)
    (t : Fin k → ℤ) (r : G) :
    let S := M * scaledBound G B
    let X := {x ∈ labelledBox T b γ r l u | F *ᵥ x ∈ residue t S}
    ∀ (c : Fin n → ℤ) {j : ℕ} (x : Fin j → Fin n → ℤ) (a : Fin j → ℝ),
      Mixture X F t x a → ∃ y ∈ X, F *ᵥ y = t ∧
        ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, a i * (c ⬝ᵥ x i : ℤ) := by
  intro S X c j x a h
  obtain ⟨i, hi⟩ := interpolationFromSplitting_aux_min a (fun i ↦ (h.1 i).2) h.2.1
    (fun i ↦ (c ⬝ᵥ x i : ℤ))
  have hx := (h.1 i).1
  by_cases h0 : B = 0 ∨ k = 0
  · refine ⟨x i, hx, ?_, hi⟩
    rcases h0 with h0 | h0
    · obtain ⟨v, hv⟩ := hx.2
      simpa [S, scaledBound, h0] using hv
    · subst k
      exact Subsingleton.elim _ _
  push Not at h0
  let γ' := fun i ↦ γ (Pi.single i 1)
  have hp := Shared.interpolationFromSplitting_aux_Proof.interpolationFromSplitting_aux_priced
    T F γ' (Nat.pos_of_ne_zero h0.2) le_rfl (Nat.pos_of_ne_zero h0.1)
    (interpolationFromSplitting_aux_splits hB) hM
  have hmem (d : Fin j) : x d ∈ Set.Icc l u ∧ T *ᵥ x d = b ∧
      Shared.Gain.label γ' (x d) = r ∧ ∃ z, F *ᵥ x d = t + (S : ℤ) • z := by
    obtain ⟨⟨hl, hu, ht, hr⟩, v, hv⟩ := (h.1 d).1
    exact ⟨⟨hl, hu⟩, ht, (interpolationFromSplitting_aux_label γ _).trans hr,
      v, by simpa using hv⟩
  obtain ⟨y, hy, hb, hg, ht, he⟩ := hp l u b t r (intVec ℝ c) x a
    (hx.1.1.trans hx.1.2.1) hmem (fun d ↦ (h.1 d).2) h.2.1 (fun e ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVec] using congrFun h.2.2 e)
  refine ⟨y, ⟨⟨hy.1, hy.2, hb, (interpolationFromSplitting_aux_label γ _).symm.trans hg⟩,
    0, by simp [ht]⟩, ht, ?_⟩
  simpa only [dotProduct, intVec, Int.cast_sum, Int.cast_mul] using he

end GroupOptimization.DeltaModularIP.StableBox
end

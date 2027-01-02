import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.CoversPolynomialsAndRounding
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

/-- Theorem 17.11 (Splitting and rounding). Uniform splitting includes a proper
subword at an intermediate positive level. Small fractional points with divisible
level round exactly, and width diverges also for the levels divisible by any Q ≥ 1. -/
theorem splittingAndRounding (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ (B s : ℕ) (ρ : ℝ), 1 ≤ B ∧ 1 ≤ s ∧ 0 < ρ ∧
      (∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
        Admissible D T F → SplittingBound (kerZ T) F B ∧
        (∀ z, Word T z → ∀ ζ, Primitive ζ → ∀ a : ℕ, B < a → F *ᵥ z = a • ζ →
          ∃ x, Word T x ∧ x ≤ z ∧ ∃ j : ℕ, 0 < j ∧ j < a ∧ F *ᵥ x = j • ζ) ∧
        Rounding T F ρ s) ∧ WidthTransfer k D := by
  obtain ⟨ρ, s, hρ, hs, round⟩ := splittingAndRounding_aux_round k D hD
  have bound : ∃ B : ℕ, 1 ≤ B ∧ ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
      (F : Matrix (Fin k) (Fin n) ℤ), Admissible D T F → SplittingBound (kerZ T) F B := by
    by_cases one : k = 1
    · subst k
      exact splittingAndRounding_aux_uniform 1 D hD
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨B, split⟩ := (coversPolynomialsAndRounding l D (by omega) hD).2.2
      (splittingAndRounding_aux_round l D hD)
    refine ⟨B+1, by omega, ?_⟩
    intro n m T F h
    refine ⟨by omega, ?_⟩
    intro z hz u hu a ha he
    obtain ⟨r, y, hy, hy'⟩ := (split T F h).2 z hz u hu a ha he
    refine ⟨r, y, hy, fun i ↦ ?_⟩
    obtain ⟨j, hj, eq⟩ := hy' i
    exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans
      (Nat.le_succ _)⟩, eq⟩
  obtain ⟨B, hB, split⟩ := bound
  refine ⟨B, s, ρ, hB, hs, hρ, ?_, splittingAndRounding_aux_transfer k D hk hD⟩
  intro n m T F h
  refine ⟨split T F h, ?_, round T F hk le_rfl h⟩
  intro z hz ζ hζ a ha he
  obtain ⟨q, hq⟩ := splittingFromLongestPartitions_aux_primitive.mp hζ
  have sp := interpolationFromSplitting_aux_splits (split T F h)
  obtain ⟨x, j, hj, lt, ht, eq, sub⟩ :=
    sp.properCuts z ζ q a hz.2.1 hq (by simpa using he) ha
  refine ⟨x, ⟨fun i ↦ ?_, ht, ?_⟩, fun i ↦ ?_, j, hj, lt, by simpa using eq⟩
  · have := hz.1 i
    have := sub i
    omega
  · rintro rfl
    have e := congrArg (q ⬝ᵥ ·) eq
    rw [mulVec_zero, dotProduct_zero, dotProduct_smul, hq, smul_eq_mul, mul_one] at e
    omega
  · have nn : 0 ≤ z i := by rcases hz.1 i with h|h <;> simp [h]
    exact (sub i).2.trans_eq (max_eq_right nn)

end GroupOptimization.DeltaModularIP.StableBox
end

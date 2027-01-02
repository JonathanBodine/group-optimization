import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.SplittingFromLongestPartitionsHelpers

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

private theorem splittingFromLongestPartitions_aux_test
    {Y : Submodule ℤ (Fin n → ℤ)} {F : Matrix (Fin k) (Fin n) ℤ} {ρ : ℝ} {s : ℕ}
    (ht : PartitionTest Y F ρ s) : LongestTest Y F ρ s := by
  intro x hx m f hf A σ u v ind hσ hu small level
  let e := (Fintype.equivFin A).symm
  let ι : Fin (Fintype.card A) ↪ Fin m :=
    e.toEmbedding.trans (Function.Embedding.subtype _)
  have sum {R : Type} [AddCommMonoid R] (g : Fin m → R) :
      ∑ i, g (ι i) = ∑ i ∈ A, g i :=
    (Equiv.sum_comp e (fun i ↦ g i.val)).trans (Finset.sum_attach A g)
  let ε := fun i ↦ (isUnit_iff_exists_inv.mpr
    (show ∃ b, σ (ι i) * b = 1 from ⟨σ (ι i), by
      have hs := hσ (ι i) (e i).property
      rcases eq_or_eq_neg_of_abs_eq hs with h | h <;> simp [h]⟩)).unit
  have hε (i) : (ε i : ℤ) = σ (ι i) := rfl
  have hlong : Longest Y x f :=
    ⟨splittingFromLongestPartitions_aux_parts.mpr hf.toParts,
      fun g hg ↦ hf.maximal g (splittingFromLongestPartitions_aux_parts.mp hg)⟩
  have hb : ∑ i, (u (ι i) : ℝ) ≤ ρ := by
    rw [← Rat.cast_sum, sum u]
    exact small
  have hlev : (∑ i, (u (ι i) * ((ε i : ℤ) : ℚ)) • intVec ℚ (F *ᵥ f (ι i))) =
      intVec ℚ (s • v) := by
    simp_rw [hε]
    rw [sum (fun i ↦ (u i * (σ i : ℚ)) • intVec ℚ (F *ᵥ f i))]
    simpa [ratGain, intVec, funext_iff, Finset.sum_apply] using level
  obtain ⟨z, hz, hg, hbox⟩ := ht x hx f hlong ι ε (u ∘ ι) (ind.comp e e.injective)
    (fun i ↦ hu _ (e i).property) hb v hlev
  refine ⟨z, hz, by simpa using hg, fun j ↦ ?_⟩
  rw [← sum (fun i ↦ min 0 (σ i * f i j)), ← sum (fun i ↦ max 0 (σ i * f i j))]
  have h := hbox j
  simp only [Pi.neg_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
    Function.comp_apply, ← Finset.sum_neg_distrib] at h
  refine ⟨le_trans (le_min ?_ ?_) h.1, le_trans h.2 (max_le ?_ ?_)⟩ <;>
    apply Finset.sum_le_sum <;> intro i _
  all_goals
    rw [← hε]
    rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs]

/-- Lemma 17.8 (Splitting from rounding on longest partitions). The partition
test gives a common splitting bound and the stated length bound for partitions
of Graver elements of the zero-level subgroup. -/
theorem splittingFromLongestPartitions (k s : ℕ) (ρ : ℝ) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ B : ℕ, ∀ {n : ℕ} (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ),
      PartitionTest Y F ρ s → SplittingBound Y F B ∧
      ∀ x, Graver (Y ⊓ kerZ F) x → ∀ {m : ℕ} (y : Fin m → Fin n → ℤ),
        Partition Y x y → m ≤ (2 * B * B.factorial)^k := by
  obtain ⟨B, hB, bound⟩ := splittingFromLongestPartitions_aux_longestSplitting k s ρ hk hs hρ hρ'
  refine ⟨B, ?_⟩
  intro n Y F test
  obtain ⟨split, length⟩ := bound Y F (splittingFromLongestPartitions_aux_test test)
  exact ⟨splittingFromLongestPartitions_aux_bound.mpr ⟨hB, split⟩,
    fun x hx _ y hy ↦ length x (splittingFromLongestPartitions_aux_graver hx) y
      (splittingFromLongestPartitions_aux_parts.mp hy)⟩

end GroupOptimization.DeltaModularIP.StableBox
end

import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.FewZeroPinsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace tuSectionForRowSpaces_aux_data

open Shared Shared.Gain Shared.Terrain
open Shared.tuSectionForRowSpaces_aux_Proof
open minorBoundOfSystem_aux_Proof fewZeroPins_aux_Proof Finset

variable {S : TUBlocks n} {r v q : ℕ}

theorem tuSectionForRowSpaces_aux_approx {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I (Fin n) ℤ} {D : ℕ} (h : MaxMinors A D) (b : I → ℤ)
    (B : Finset (Fin n)) (y : Fin n → ℝ) (on : On B y) {δ : ℝ}
    (nonneg : 0 ≤ δ) (small : δ ≤ 1) (box : Load y δ)
    (eq : realMatrix A *ᵥ y = fun i ↦ (b i : ℝ)) :
    ∃ z : Fin n → ℚ, 0 ≤ z ∧ On B z ∧ ‖z‖ ≤ 2 * δ ∧
      overQ A *ᵥ z = (fun i ↦ (b i : ℚ)) := by
  rcases nonneg.eq_or_lt with hδ|hδ
  · have yz : y = 0 := funext fun i ↦ le_antisymm ((box i).2.trans_eq hδ.symm) (box i).1
    have bz (i) : b i = 0 := by
      have e := congrFun eq i
      simpa [yz] using e.symm
    exact ⟨0, le_rfl, fun _ _ ↦ rfl, by simp [nonneg], by ext; simp [bz]⟩
  let l := ⌊1 / δ⌋₊
  have lh : 1 ≤ l := Nat.le_floor (by simpa using (one_le_div hδ).mpr small)
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l from lh)
  have le : (l : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have lower : 1 ≤ (2 * δ) * l := by
    have h' : 1 < ((l : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have p : (1 : ℝ) ≤ l := by exact_mod_cast lh
    nlinarith [mul_le_mul_of_nonneg_right p hδ.le]
  have supp : On B ((l : ℝ) • y) := fun i hi ↦ by simp [on i hi]
  have unit (i) : 0 ≤ ((l : ℝ) • y) i ∧ ((l : ℝ) • y) i ≤ 1 :=
    ⟨mul_nonneg lp.le (box i).1, (mul_le_mul_of_nonneg_left (box i).2 lp.le).trans le⟩
  have e : realMatrix A *ᵥ ((l : ℝ) • y) = fun i ↦ (((l : ℤ) • b) i : ℝ) := by
    rw [mulVec_smul, eq]; ext; simp
  obtain ⟨v, hv, inside, av, _, den⟩ := basicBox A h B ∅ _ _ supp unit e
  choose a ha using den
  let z := fun i ↦ (a i : ℚ) / (D.factorial : ℚ) / l
  have hz (i) : (z i : ℝ) = v i / l := by
    have dp : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos D).ne'
    simp [z, ← ha i, mul_div_cancel_left₀ _ dp]
  have pos (i) : 0 ≤ z i := by
    have : (0:ℝ) ≤ (z i : ℝ) := (hz i).symm ▸ div_nonneg (inside i).1 lp.le
    exact_mod_cast this
  refine ⟨z, pos, ?_, ?_, ?_⟩
  · intro i hi
    exact Rat.cast_eq_zero (α := ℝ) |>.mp (by rw [hz, hv i hi, zero_div])
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr
    intro i
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, hz, abs_of_nonneg (div_nonneg (inside i).1 lp.le)]
    exact (div_le_iff₀ lp).mpr ((inside i).2.trans lower)
  · have he : realMatrix A *ᵥ (fun i ↦ (z i : ℝ)) = fun i ↦ (b i : ℝ) := by
      rw [show (fun i ↦ (z i : ℝ)) = (l : ℝ)⁻¹ • v by ext i; rw [hz]; simp [div_eq_mul_inv, mul_comm],
        mulVec_smul, av, ← e, mulVec_smul, inv_smul_smul₀ lp.ne', eq]
    funext i
    apply Rat.cast_injective (α := ℝ)
    simpa [realMatrix, overQ, mulVec, dotProduct] using congrFun he i

end tuSectionForRowSpaces_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end

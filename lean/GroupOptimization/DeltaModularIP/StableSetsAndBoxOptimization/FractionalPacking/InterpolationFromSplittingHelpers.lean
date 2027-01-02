import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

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

theorem interpolationFromSplitting_aux_splits {T : Matrix (Fin m) (Fin n) ℤ}
    {F : Matrix (Fin k) (Fin n) ℤ} {B : ℕ} (hB : SplittingBound (kerZ T) F B) :
    Shared.Gain.Splits T F B := by
  intro u ht hn
  obtain ⟨p, q, a, ha, hp, he⟩ := Shared.Gain.primitive_gain _ hn
  obtain ⟨j, v, hv, h⟩ := (splittingFromLongestPartitions_aux_bound.mp hB).2 u ht p q a ha hp he
  choose w hw hb hg using h
  exact ⟨p, q, j, v, w, hp, hv.total, fun i ↦
    ⟨hv.mem i, hg i, ⟨hw i, hb i⟩, hv.signs i⟩⟩

theorem interpolationFromSplitting_aux_label [AddCommGroup G]
    (γ : (Fin n → ℤ) →+ G) (x : Fin n → ℤ) :
    Shared.Gain.label (fun i ↦ γ (Pi.single i 1)) x = γ x := by
  unfold Shared.Gain.label
  simp_rw [← map_zsmul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

end GroupOptimization.DeltaModularIP.StableBox
end

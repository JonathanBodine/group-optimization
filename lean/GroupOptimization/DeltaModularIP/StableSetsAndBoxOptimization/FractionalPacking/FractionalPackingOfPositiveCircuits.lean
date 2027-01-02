import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-- Theorem 17.2 (Fractional packing of positive circuits). Bounding the number
of disjoint positive circuits of a TU matrix bounds every fractional packing. -/
theorem fractionalPackingOfPositiveCircuits (q : ℕ) :
    ∃ c : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ), TU T →
      DisjointBound (PositiveCircuit T) q → PackingBound (PositiveCircuit T) c := by
  obtain ⟨c, _, bound⟩ := Shared.Gain.positivePacking q
  refine ⟨c, ?_⟩
  intro n m T hT hq
  obtain ⟨r, f, full, span⟩ := Shared.Cap.exists_presentation_submatrix T
  let U := T.submatrix f id
  have tu : TU U := hT.submatrix f id
  have limit : Shared.Gain.PackLimit U Finset.univ q := by
    intro l x hx load
    choose y hy le using fun j ↦ Shared.Gain.positive_subcircuit tu full (hx j)
    apply hq l y
    · intro j
      obtain ⟨⟨_, bits, ker, nz⟩, minimal⟩ := hy j
      have kerT : T *ᵥ y j = 0 := Shared.Gain.int_combined_kernel_mono
        (span.ge.trans le_sup_left) ker ker
      exact ⟨⟨bits, kerT, nz⟩, fun v pos ne h ↦
        minimal v pos ne (Shared.Gain.real_kernel_mono span.le h)⟩
    · exact fun i ↦ (Finset.sum_le_sum fun j _ ↦ le j i).trans (load i)
  intro I _ x w hx hw load
  refine Shared.Gain.packed_words tu full (bound U Finset.univ tu full limit)
    x w ?_ hw load
  intro j
  obtain ⟨⟨bits, ker, nz⟩, _⟩ := hx j
  exact ⟨fun i hi ↦ (hi (Finset.mem_univ i)).elim, bits,
    funext fun i ↦ congrFun ker (f i), nz⟩

end GroupOptimization.DeltaModularIP.StableBox
end

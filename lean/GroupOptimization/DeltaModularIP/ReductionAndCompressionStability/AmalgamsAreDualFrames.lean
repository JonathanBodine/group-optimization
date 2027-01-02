import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ClearingDecompositionHelpers
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.TriangleCellsHelpers
import GroupOptimization.DeltaModularIP.Shared.Pair.Refine

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Lemma B.16 (Amalgams are dual frames). Across the partition A, Aᶜ,
a graphic amalgam has a dual represented by a graphic frame with small cells
refining that partition. Every cell has order at most two in V. -/
theorem amalgamsAreDualFrames [Fintype E] (V : BinarySpace E) (A : Set E)
    (amalgam : GraphicAmalgam V A) :
    ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (F : GraphicFrame E Θ C),
      F.Represents (dual V) ∧ F.SmallCells ∧
      (∀ c, block F.cell c ⊆ A ∨ block F.cell c ⊆ Aᶜ) ∧
      ∀ c, conn V (block F.cell c) ≤ 2 := by
  obtain ⟨I, T, _, _, p, X, h, refineP, eq, cells⟩ :=
    Pair.refineJoin V A ((graphicAmalgam_iff V A).mp amalgam)
  obtain ⟨F, L, small, tag, col, spec⟩ := triangleCells_aux_frame p X h cells
  have ker : LinearMap.ker L = V := by
    ext x
    rw [eq, LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_ker]
    exact spec x 0
  have fiber_eq (c) : block F.cell c = block p c.val := by
    ext e
    change F.cell e = c ↔ p e = c.val
    rw [← tag, Subtype.ext_iff]
  refine ⟨T, Set.range p, inferInstance, inferInstance, F, ?_, small, ?_, ?_⟩
  · intro y
    let g := dotProductBilin (ZMod 2) (ZMod 2) y
    constructor
    · intro mem
      have le : LinearMap.ker L ≤ LinearMap.ker g := by
        rw [ker]
        intro x hx
        exact (dotProduct_comm y x).trans (Binary.mem_dual.mp mem x hx)
      obtain ⟨f, hf⟩ := triangleCells_aux_factor L g le
      refine ⟨f, fun i ↦ ?_⟩
      rw [← col, hf]
      change y i = y ⬝ᵥ Pi.single i 1
      rw [dotProduct_single, mul_one]
    rintro ⟨f, hf⟩
    have eqg : g = f.comp L := by
      apply LinearMap.ext
      intro x
      have sum : x = ∑ i, x i • (Pi.single i (1 : ZMod 2)) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · exact fun i _ ne ↦ by simp [ne.symm]
        simp
      rw [sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, map_smul, LinearMap.comp_apply, col, ← hf]
      change x i • (y ⬝ᵥ Pi.single i 1) = _
      rw [dotProduct_single, mul_one]
    refine Binary.mem_dual.mpr fun x hx ↦ ?_
    rw [dotProduct_comm]
    change g x = 0
    rw [eqg, LinearMap.comp_apply, LinearMap.mem_ker.mp (ker.symm ▸ hx : x ∈ LinearMap.ker L), map_zero]
  · rintro ⟨c, e, rfl⟩
    rw [fiber_eq]
    have same (i) (hi : i ∈ block p (p e)) : i ∈ A ↔ e ∈ A := by
      simpa [Pair.shore] using refineP i e hi
    by_cases he : e ∈ A
    · exact .inl fun i hi ↦ (same i hi).mpr he
    exact .inr fun i hi h ↦ he ((same i hi).mp h)
  intro c
  rw [fiber_eq, conn_eq, eq]
  exact cells.cutOrder_le c.val

end GroupOptimization.DeltaModularIP.Reduction
end

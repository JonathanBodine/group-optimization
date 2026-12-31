import GeneralDeltaIP.Packing.Basic
import GeneralDeltaIP.Triangular.Duality

/-! # Orthogonal duality for fully cross-disjoint lists

Reverse the list and exchange its cycles with the cocycles. Orthogonal
integer lifts transpose the pairing on every disjoint pair.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}

theorem FullList.dual_exists {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}
    (h : FullList A x t) (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    ∃ y : Fin k → ι → ZMod 2, ∃ u, FullList B y u := by
  have he (i : Fin k) : ∃ u, cocycle B u = x i := by
    rw [← mem_rowSpace_iff, ha]
    exact h.cycle i
  choose u hu using he
  have hd (i j : Fin k) : Apart (cocycle B (u j.rev)) (cocycle A (t i.rev)) := by
    rw [hu]
    exact h.cross _ _
  refine ⟨fun i => cocycle A (t i.rev), fun j => u j.rev,
    ⟨⟨?_, fun i j _ => (hd i j).symm, ?_, ?_⟩, fun i j => (hd i j).symm⟩⟩
  · intro i
    rw [ha, dual_dual]
    exact cocycle_mem _ _
  · intro i
    rw [← pairing_dual ho ha (hd i i), hu]
    exact h.diagonal i.rev
  · intro i j hij
    rw [← pairing_dual ho ha (hd i j), hu]
    exact h.upper _ _ (Fin.rev_lt_rev.mpr hij)

theorem fullLength_dual_le (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    fullLength A ≤ fullLength B := by
  obtain ⟨_, _, h⟩ := exists_longest_full A
  obtain ⟨_, _, hb⟩ := h.dual_exists ho ha
  exact hb.le_fullLength

theorem sigma_dual_le (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma (dual U) ≤ sigma U := by
  obtain ⟨r, A, hA, he⟩ := exists_optimal_full U
  obtain ⟨s, B, hp, hi, hb⟩ := exists_simultaneous_presentation (dual (Cap.rowSpace A))
  have hB : Lifts B (dual U) := by
    refine ⟨hi, ?_⟩
    rw [modTwo_dual, hA.modTwo_eq] at hb
    exact hb
  have ho : B * Aᵀ = 0 := by
    simpa using congrArg Matrix.transpose (hA.presents.orthogonal hp)
  rw [← he]
  apply hB.sigma_le.trans
  exact fullLength_dual_le ho (by rw [hB.2, dual_dual, hA.2])

@[simp] theorem sigma_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma (dual U) = sigma U :=
  le_antisymm (sigma_dual_le U) (by simpa using sigma_dual_le (dual U))

end GroupOptimization.GeneralDeltaIP.Triangular

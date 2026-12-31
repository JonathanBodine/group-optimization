import GeneralDeltaChallenges.FlagDual
import GeneralDeltaIP.FlagDual.Grade
import GeneralDeltaIP.Flags.Counting

/-! # Complementing and reversing a maximizing flag -/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Finset

variable {ι : Type} [Fintype ι]

/-- The layer at position i moves to position k − (i + 1). This remains
injective on layer positions even if some consecutive sets coincide. -/
theorem nonregularity_le_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    nonregularity U ≤ nonregularity (dual U) := by
  classical
  obtain ⟨k,F,hk,hm,h₀,h₁,eq⟩ := nonregularity_mem U
  let G := fun i : ℕ ↦ (F (k - i))ᶜ
  have mono : Monotone G := fun _ _ h ↦ Set.compl_subset_compl.mpr (hm (Nat.sub_le_sub_left h k))
  rw [← eq]
  refine le_trans ?_ (bad_le (dual U) (F := G) hk mono (by simp [G,h₁]) (by simp [G,h₀]))
  refine card_le_card_of_injOn (fun i ↦ k - (i + 1)) ?_ ?_
  · intro i hi
    obtain ⟨lt,hn⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    refine mem_filter.mpr ⟨mem_range.mpr (show k - (i + 1) < k by omega),?_⟩
    dsimp only [G]
    rw [show k - (k - (i + 1)) = i + 1 by omega,
      show k - (k - (i + 1) + 1) = i by omega]
    exact fun reg ↦ hn (regular_grade_of_dual (hm (Nat.le_succ i)) reg)
  intro i hi j hj hij
  change k - (i + 1) = k - (j + 1) at hij
  have := mem_range.mp (mem_filter.mp hi).1
  have := mem_range.mp (mem_filter.mp hj).1
  omega

theorem dual_eq : Dual := by
  intro ι _ U
  exact le_antisymm (by simpa using nonregularity_le_dual (dual U)) (nonregularity_le_dual U)

end GroupOptimization.GeneralDeltaIP.Flag

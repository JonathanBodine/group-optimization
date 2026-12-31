import GeneralDeltaChallenges.Regularity
import GeneralDeltaIP.Binary.Metric

/-! # Existence and stability of closest regular binary spaces -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Matrix

variable {ι : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}

theorem regular_bot : Regular (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  refine ⟨0,0,emptyRows_isTotallyUnimodular _,?_⟩
  simp [rowSpace]

theorem exists_closest (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ R, Regular R ∧ distance U R = regularDistance U := by
  have h : {k : ℕ | ∃ R, Regular R ∧ distance U R = k}.Nonempty :=
    ⟨_,⊥,regular_bot,rfl⟩
  exact Nat.sInf_mem h

theorem Regular.bound (h : Regular V) (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ distance U V :=
  Nat.sInf_le (s := {k : ℕ | ∃ R, Regular R ∧ distance U R = k}) ⟨V,h,rfl⟩

theorem regularDistance_le_iff {a : ℕ} :
    regularDistance U ≤ a ↔ ∃ R, Regular R ∧ distance U R ≤ a := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  exact ⟨fun h ↦ ⟨R,hr,he.trans_le h⟩,fun ⟨_,h,hb⟩ ↦ (h.bound U).trans hb⟩

theorem regularDistance_le_finrank (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ finrank (ZMod 2) U := by
  apply (regular_bot.bound U).trans
  rw [distance,finrank_bot,max_eq_left (Nat.zero_le _)]
  exact Nat.sub_le _ _

theorem Regular.zero (h : Regular U) : regularDistance U = 0 :=
  Nat.eq_zero_of_le_zero ((h.bound U).trans_eq (distance_self U))

variable [Fintype ι]

theorem regularDistance_eq_zero_iff : regularDistance U = 0 ↔ Regular U := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  exact ⟨fun h ↦ (distance_eq_zero_iff U R).mp (he.trans h) ▸ hr,Regular.zero⟩

/-- Perturbing the input by k costs at most k in the comparison bound. -/
theorem regularDistance_triangle (U V : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ distance U V + regularDistance V := by
  obtain ⟨R,hr,he⟩ := exists_closest V
  rw [← he]
  exact (hr.bound U).trans (distance_triangle U V R)

end GroupOptimization.GeneralDeltaIP.Binary

import GeneralDeltaChallenges.Cost
import GeneralDeltaIP.SparseRepair.Basic

/-! # Sum of codimensions and its regular minimum -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

section Metric

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] (U V W : Submodule K E)

@[simp] theorem codimSum_self : codimSum U U = 0 := by
  unfold codimSum deficit
  rw [inf_idem, Nat.sub_self, add_zero]

theorem codimSum_comm : codimSum U V = codimSum V U := Nat.add_comm _ _

theorem distance_le_codimSum : distance U V ≤ codimSum U V := by
  rw [distance_eq_max_deficit, codimSum]
  omega

theorem codimSum_le_twice_distance : codimSum U V ≤ 2 * distance U V := by
  rw [distance_eq_max_deficit, codimSum]
  omega

variable [FiniteDimensional K E]

theorem codimSum_add_twice_finrank_inf :
    codimSum U V + 2 * finrank K ↥(U ⊓ V) = finrank K U + finrank K V := by
  have := Submodule.finrank_mono (inf_le_left : U ⊓ V ≤ U)
  have := Submodule.finrank_mono (inf_le_right : U ⊓ V ≤ V)
  unfold codimSum deficit
  rw [inf_comm V U]
  omega

omit [FiniteDimensional K E] in
theorem codimSum_of_le {A B : Submodule K E} (h : A ≤ B) :
    codimSum A B = finrank K B - finrank K A := by
  unfold codimSum deficit
  rw [inf_eq_left.mpr h, inf_eq_right.mpr h, Nat.sub_self, zero_add]

/-- The two overlaps inside the middle space intersect in a subspace of
the outer overlap, and their sum has dimension at most the middle rank. -/
theorem codimSum_triangle : codimSum U W ≤ codimSum U V + codimSum V W := by
  have := codimSum_add_twice_finrank_inf U V
  have := codimSum_add_twice_finrank_inf V W
  have := codimSum_add_twice_finrank_inf U W
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (V ⊓ W)
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊔ (V ⊓ W) ≤ V from sup_le inf_le_right inf_le_left)
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊓ (V ⊓ W) ≤ U ⊓ W from inf_le_inf inf_le_left inf_le_right)
  omega

end Metric

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

theorem exists_min_cost : ∃ R, Regular R ∧ codimSum U R = regularCost U := by
  have h : {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}.Nonempty :=
    ⟨_, ⊥, regular_bot, rfl⟩
  exact Nat.sInf_mem h

theorem regularCost_le {R : Submodule (ZMod 2) (ι → ZMod 2)} (hR : Regular R) :
    regularCost U ≤ codimSum U R :=
  Nat.sInf_le (s := {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}) ⟨R, hR, rfl⟩

theorem regularCost_le_iff (a : ℕ) :
    regularCost U ≤ a ↔ ∃ R, Regular R ∧ codimSum U R ≤ a := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  exact ⟨fun h ↦ ⟨R, hr, he.trans_le h⟩, fun ⟨_, h, hb⟩ ↦ (regularCost_le U h).trans hb⟩

theorem regularDistance_le_regularCost : regularDistance U ≤ regularCost U := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  exact (hr.bound U).trans ((distance_le_codimSum U R).trans_eq he)

theorem regularCost_le_twice_regularDistance : regularCost U ≤ 2 * regularDistance U := by
  obtain ⟨R, hr, he⟩ := exists_closest U
  rw [← he]
  exact (regularCost_le U hr).trans (codimSum_le_twice_distance U R)

end GroupOptimization.GeneralDeltaIP.Binary

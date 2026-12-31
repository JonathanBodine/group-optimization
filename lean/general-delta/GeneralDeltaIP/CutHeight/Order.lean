import GeneralDeltaChallenges.SafeThresholds

/-! # Implication closure of the admissible cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}

theorem join_mem (hx : X ∈ D.L) (hy : Y ∈ D.L) : X ∪ Y ∈ D.L :=
  D.ring.1 hx hy

theorem meet_mem (hx : X ∈ D.L) (hy : Y ∈ D.L) : X ∩ Y ∈ D.L :=
  D.ring.2 hx hy

theorem principal (D : CutSystem I V G) (x : V) :
    ∃ X ∈ D.L, x ∈ X ∧ ∀ y ∈ X, D.Implies x y := by
  let F := D.L.filter fun Z ↦ x ∈ Z
  have full : (univ : Finset V) ∈ F := mem_filter.mpr ⟨D.full, mem_univ _⟩
  obtain ⟨X, hx, least⟩ := F.exists_min_image card ⟨_, full⟩
  obtain ⟨ok, mem⟩ := mem_filter.mp hx
  refine ⟨X, ok, mem, fun y hy Y hY hy' ↦ ?_⟩
  have both : X ∩ Y ∈ F := mem_filter.mpr ⟨meet_mem ok hY, mem_inter.mpr ⟨mem,hy'⟩⟩
  have eq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (least _ both)
  exact (mem_inter.mp (eq.symm ▸ hy : y ∈ X ∩ Y)).2

theorem closed (mon : ∀ x ∈ X, ∀ y, D.Implies x y → y ∈ X) : X ∈ D.L := by
  let F := D.L.filter fun Z ↦ Z ⊆ X
  have empty : ∅ ∈ F := mem_filter.mpr ⟨D.empty,empty_subset _⟩
  obtain ⟨Y, hy, most⟩ := F.exists_max_image card ⟨_,empty⟩
  obtain ⟨ok,sub⟩ := mem_filter.mp hy
  have eq : X = Y := by
    refine Subset.antisymm (fun x hx ↦ ?_) sub
    obtain ⟨A,ha,mem,force⟩ := principal D x
    have both : Y ∪ A ∈ F := mem_filter.mpr ⟨join_mem ok ha,
      union_subset sub (fun y h ↦ mon x hx y (force y h))⟩
    have yeq := eq_of_subset_of_card_le (subset_union_left (s₁ := Y) (s₂ := A)) (most _ both)
    rw [yeq]
    exact mem_union_right _ mem
  rwa [eq]

omit [DecidableEq V] in
theorem mem_above {r : ℝ} : x ∈ above h r ↔ r ≤ h x := by simp [above]

omit [DecidableEq V] in
theorem above_anti {r s : ℝ} (le : r ≤ s) : above h s ⊆ above h r :=
  fun _ m ↦ mem_above.mpr (le.trans (mem_above.mp m))

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem

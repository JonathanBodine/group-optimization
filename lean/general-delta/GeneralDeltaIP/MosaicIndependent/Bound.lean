import GeneralDeltaIP.MosaicIndependent.Basic

/-! # Finite rank bound for a cell after local simplification -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

variable [Fintype E]

theorem of_free (h : Free (dual U) p) : Clear U p := by
  intro c x hx sub
  have inside : restrictCoords (ZMod 2) (fiber p c) x ∈ sectionSpace U (fiber p c) :=
    mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ by_contra fun hn ↦ i.property (sub hn),rfl⟩
  have orth := dual_project (dual U) (fiber p c)
  rw [dual_dual,h c] at orth
  rw [← orth] at inside
  funext i
  by_cases hi : i ∈ fiber p c
  · have pair := mem_dual.mp inside (Pi.single ⟨i,hi⟩ 1) Submodule.mem_top
    simpa [single_dotProduct] using pair
  exact by_contra fun ne ↦ hi (sub ne)

theorem Clear.rank (h : Clear U p) (model : Focus.Model U p) (c : C) :
    finrank (ZMod 2) (project U (fiber p c)) ≤ 2 := by
  have zero : sectionSpace U (fiber p c) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
    rw [h c x hx (Pair.mem_onSet.mp (show x ∈ Pair.onSet U (fiber p c) from
      ⟨hx,LinearMap.mem_ker.mpr hz⟩)).2,map_zero]
    exact Submodule.zero_mem _
  rw [← cutOrder_add_finrank_sectionSpace,zero,finrank_bot,add_zero]
  exact model.order c

theorem after_simplifying (h : Clear U p) (model : Focus.Model U p)
    (no : ∀ i, ¬ Repeat U p i) (c : C) :
    (fiber p c).ncard ≤ 3 ∧
    (fiber p c).ncard ≤ finrank (ZMod 2) (project U (fiber p c)) + 1 := by
  have bound := simpleBound _ (simpleCells no c) Set.univ
  rw [Nat.card_coe_set_eq,Set.ncard_univ,Nat.card_coe_set_eq] at bound
  have count := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (finrank_project_le (project U (fiber p c)) Set.univ))
  have small := h.rank model c
  clear bound
  generalize finrank (ZMod 2) (project U (fiber p c)) = r at *
  interval_cases r <;> omega

end GroupOptimization.GeneralDeltaIP.Mosaic

import GeneralDeltaIP.TerminalLoad.Basic

/-! # Stability under adding the span of a selection of markers -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations
open scoped Classical

variable {E C J R : Type} [Fintype E] [Fintype J]
    {A X : Space E} {p : E → C} {c : E → J} {g : Bits E →ₗ[ZMod 2] Bits R}

theorem Stage.stable (stage : Stage A p g X c) (ind : Clique.Independent A p)
    (S : Set (Marker X c)) : Clique.Independent (A ⊔ (only S).map (load X c)) p := by
  intro T x hx
  obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  let D : Set (Marker X c) := {a | ∃ i, c i = a.1 ∧ p i ∈ T}
  have hd : D.indicator w ∈ only S := by
    refine ⟨Submodule.mem_top, LinearMap.mem_ker.mpr ?_⟩
    funext a
    change D.indicator w a.val = 0
    by_cases ha : a.val ∈ D
    · rw [Set.indicator_of_mem ha]
      exact congrFun (LinearMap.mem_ker.mp hw.2) a
    exact Set.indicator_of_notMem ha _
  have at_coord (a : Marker X c) (i : E) (hi : a.2.val i ≠ 0) :
      a ∈ D ↔ i ∈ p ⁻¹' T := by
    have ci : c i = a.1 := (mem_piece.mp a.2.property).2 hi
    refine ⟨?_, fun hit ↦ ⟨i, ci, hit⟩⟩
    rintro ⟨j, cj, hj⟩
    exact (show p i ∈ T from (stage.refines j i (cj.trans ci.symm)) ▸ hj)
  refine Submodule.mem_sup.mpr ⟨_, ind T u hu, _, ⟨_, hd, rfl⟩, ?_⟩
  funext i
  rw [load_apply, load_apply]
  by_cases hi : i ∈ p ⁻¹' T
  · rw [Set.indicator_of_mem hi, Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hi,
      Finset.sum_apply, Finset.sum_apply]
    apply congrArg (u i + ·)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.2.val i = 0
    · simp [ha]
    rw [Set.indicator_of_mem ((at_coord a i ha).mpr hi)]
  rw [Set.indicator_of_notMem hi, Pi.add_apply, Set.indicator_of_notMem hi, zero_add,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a.2.val i = 0
  · simp [ha]
  rw [Set.indicator_of_notMem (mt (at_coord a i ha).mp hi), zero_smul, Pi.zero_apply]

end GroupOptimization.GeneralDeltaIP.Terminal

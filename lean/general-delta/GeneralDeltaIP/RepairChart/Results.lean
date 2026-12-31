import GeneralDeltaChallenges.RepairChart
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.WingCost.Basic

/-! # Detecting coordinates and freely prescribed entries -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Binary Relations Block
open scoped Classical

theorem rankRules : RankRules := by
  intro I _ U A
  have dim : finrank (ZMod 2) (project U A) + finrank (ZMod 2) (center U A) =
      finrank (ZMod 2) U := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) A)
  refine ⟨?_, ?_, dim⟩
  · have iff : sees U A ↔ center U A = ⊥ := by
      constructor
      · intro h
        apply eq_bot_iff.mpr
        intro x hx
        obtain ⟨hu, hz⟩ := Wing.mem_center_iff.mp hx
        rw [Submodule.mem_bot]
        exact h x hu hz
      intro eq x hx hz
      have mem := Wing.mem_center_iff.mpr (show x ∈ U ∧ zeroOn A x from ⟨hx, hz⟩)
      rwa [eq, Submodule.mem_bot] at mem
    rw [iff, ← Submodule.finrank_eq_zero]
    omega
  have full : onto U A ↔ project U A = ⊤ := by
    constructor
    · intro surj
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x, hx, eq⟩ := surj (fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0)
      refine mem_project.mpr ⟨x, hx, funext fun i ↦ ?_⟩
      change x i.val = y i
      simpa only [dite_eq_left i.property] using eq i.val i.property
    intro eq y
    have mem : restrictCoords (ZMod 2) A y ∈ project U A := by rw [eq]; trivial
    obtain ⟨x, hx, same⟩ := mem_project.mp mem
    exact ⟨x, hx, fun i hi ↦ congrFun same ⟨i, hi⟩⟩
  rw [full, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_pi (R := ZMod 2)]
  exact ⟨fun eq ↦ by rw [eq, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- Extend the free list using only coordinates from the detecting list. -/
theorem thinList : ThinList := by
  intro I _ U A B free detect
  obtain ⟨C, sub, dis, full, add⟩ := Grid.rank_extend U A B
  have rankA := (rankRules U A).2.1.mp free
  have rankAB := (rankRules U (A ∪ B)).1.mp detect
  refine ⟨C, sub, dis, (rankRules U _).1.mpr (full.trans rankAB), (rankRules U _).2.1.mpr ?_⟩
  rw [Set.ncard_union_eq dis, ← rankA]
  exact add

theorem chartOn : ChartOn := by
  intro I _ U A detect
  have free : onto U ∅ := fun _ ↦ ⟨0, U.zero_mem, by simp⟩
  obtain ⟨C, sub, _, both⟩ := thinList U ∅ A free (by simpa)
  rw [Set.empty_union] at both
  exact ⟨C, sub, both, ((rankRules U C).2.1.mp both.2).symm.trans ((rankRules U C).1.mp both.1)⟩

theorem sectionRank : SectionRank := by
  intro I _ U A
  rw [← (rankRules U A).2.2, add_comm]
  exact Nat.add_le_add_left (Grid.Capacity.card U A) _

end GroupOptimization.GeneralDeltaIP.PairRepair

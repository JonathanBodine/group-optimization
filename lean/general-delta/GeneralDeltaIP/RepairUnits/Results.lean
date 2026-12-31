import GeneralDeltaChallenges.RepairChart

/-! # Unit readings of a binary chart -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Finset
open scoped Classical

theorem onUnits : OnUnits := by
  intro I _ U A
  constructor
  · intro onto i _
    exact onto (fun j ↦ if j = i then 1 else 0)
  intro units y
  choose x mem read using fun i : A ↦ units i.val i.property
  refine ⟨∑ i : A, y i.val • x i,U.sum_mem (fun i _ ↦ U.smul_mem _ (mem i)),?_⟩
  intro j hj
  unfold Bits at x
  erw [Finset.sum_apply,sum_eq_single_of_mem (⟨j,hj⟩ : A) (mem_univ _)]
  · simp [read _ j hj]
  intro i _ ne
  have diff : j ≠ i.val := fun eq ↦ ne (Subtype.ext eq.symm)
  simp [read i j hj,diff]

theorem unitElementary : UnitElementary := by
  intro I _ U A basis i hi x hx unit
  have one : x i = 1 := by simp [unit i hi]
  refine ⟨hx,fun eq ↦ one_ne_zero (one.symm.trans (congrFun eq i)),?_⟩
  intro y hy nz sub
  have off (j) (hj : j ∈ A) (ne : j ≠ i) : y j = 0 :=
    by_contra fun n ↦ sub (show j ∈ Function.support y from n) ((unit j hj).trans (ite_eq_right ne))
  have hit : y i ≠ 0 := by
    intro zero
    apply nz
    apply basis.1 y hy
    intro j hj
    by_cases eq : j = i
    · rwa [eq]
    exact off j hj eq
  have same : x - y = 0 := by
    apply basis.1 _ (U.sub_mem hx hy)
    intro j hj
    apply sub_eq_zero.mpr
    by_cases eq : j = i
    · rw [eq,one]
      exact ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit).symm
    rw [unit j hj,ite_eq_right eq,off j hj eq]
  rw [sub_eq_zero.mp same]

end GroupOptimization.GeneralDeltaIP.PairRepair

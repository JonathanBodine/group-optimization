import GeneralDeltaChallenges.RepairFinish
import GeneralDeltaIP.RepairActive.Results
import GeneralDeltaIP.GroupOpen.Enlarge
import GeneralDeltaIP.Binary.Metric

/-! # Bounding the terminal repair and summing the costs of rank reductions -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Binary Function Finset
open scoped Classical

/-- Every active coordinate in a section is witnessed by an elementary
word in the original space. Its output is short by hypothesis. -/
theorem quiet : Quiet := by
  rintro I _ U _ O m s ⟨H, rfl⟩ dim short
  apply smallActive _ O m s ((Submodule.finrank_map_le _ _).trans dim)
  apply smallOnPins U O Set.univ H m (fun x _ zero ↦ funext fun i ↦ zero i trivial)
    (Set.subset_univ H)
  intro x atom
  apply short
  refine ⟨atom.1, fun eq ↦ atom.2.1 (fun i _ ↦ congrFun eq i), ?_⟩
  intro y hy nz sub
  have same : y = x := funext fun i ↦ atom.2.2 y hy
    (fun zero ↦ nz (funext fun j ↦ zero j trivial)) (fun _ h ↦ ⟨sub h.1, h.2⟩)
    i trivial
  rw [same]

/-- A maximum clean section controls the number of groups needed in the
enlargement. Passing to its even subspace preserves the distance bound. -/
theorem endRepair_of_rules (act : ActiveIdentity)
    (ex : EvenExtension) (mx : MaxClean) : EndRepair := by
  intro E M _ _ T n even short bound
  obtain ⟨s, r, best⟩ := mx T
  obtain ⟨L, sec, clean, _, count⟩ := best.1
  have few := quiet T L _ _ _ sec (bound L sec clean) short
  rw [← act L, count] at few
  obtain ⟨W, sub, cost, gen⟩ := enlarge T s r even best
  obtain ⟨R, low, high, parity, pairs⟩ := ex T W sub even gen
  refine ⟨R, parity, pairs, ?_⟩
  rw [distance_of_le low, Nat.sub_le_iff_le_add, add_comm]
  exact (Submodule.finrank_mono high).trans (cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 few) _))

/-- Every reduction spends at most the decrease in rank. A single final
repair is charged at the maximum finishing cost over all smaller ranks. -/
theorem evenRepair_of_reduce (step : ReduceOrFinish) : EvenRepair := by
  intro E M _ _ T n even bound
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rcases step T n even bound with ⟨R, parity, gen, cost⟩ | ⟨W, parity, s, lt, lim, cost⟩
    · refine ⟨R, parity, gen, cost.trans ?_⟩
      exact (Finset.le_sup (f := finishCost) (mem_range.mpr (Nat.lt_succ_self n))).trans
        (Nat.le_add_left _ n)
    obtain ⟨R, ok, gen, spent⟩ := ih s lt W parity lim
    refine ⟨R, ok, gen, (distance_triangle T W R).trans ((Nat.add_le_add cost spent).trans ?_)⟩
    have mono : (range (s+1)).sup finishCost ≤ (range (n+1)).sup finishCost :=
      Finset.sup_mono (Finset.range_mono (by omega))
    unfold repairCost
    omega

end GroupOptimization.GeneralDeltaIP.PairRepair

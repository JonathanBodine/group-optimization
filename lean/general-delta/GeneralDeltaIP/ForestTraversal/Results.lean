import GeneralDeltaChallenges.ForestTraversal
import GroupOptimization.Minimization.Masks

/-! # Reading all forest paths by iterating the parent function -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem reaches {m : ℕ} (T : ForestLift.Tree (Fin m)) (valid : Valid T)
    {t v : Fin m} (mem : t ∈ T.P v) : ∃ j < T.ht v, T.up^[j] v = t := by
  have active : v ∈ live T := by
    by_contra h
    rw [valid.1 v h] at mem
    exact mem
  have down := valid.2 v active
  by_cases eq : t = v
  · exact ⟨0,by omega,eq.symm⟩
  have prev : t ∈ T.P (T.up v) := by
    rw [T.prev]
    exact ⟨mem,eq⟩
  obtain ⟨j,hj,hit⟩ := reaches T valid prev
  exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,hit]⟩
termination_by T.ht v

private theorem nested_iterate {m : ℕ} (T : ForestLift.Tree (Fin m)) (j : ℕ) (v : Fin m) :
    T.P (T.up^[j] v) ⊆ T.P v := by
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',T.prev]
    exact Set.sdiff_subset.trans ih

theorem traversal : Traversal := by
  intro m T valid active bound v
  ext t
  constructor
  · intro h
    obtain ⟨j,hj,hit⟩ := reaches T valid h
    exact ⟨(active t).mp (T.active h),⟨j,hj.trans_le (bound v)⟩,hit⟩
  rintro ⟨ne,j,hit⟩
  apply nested_iterate T j.val v
  rw [hit]
  exact (active t).mpr ne

theorem walkCode : WalkCode := by
  intro Ω E m j up v data start count
  let state := fun i k ↦ (up i)^[k] (v i)
  have store : Storage E j (fun i k ↦ .idx (state i k).val) (fun _ _ _ ↦ True) := by
    constructor
    · exact (data.len.idx_time.pull Sigma.fst).mono fun i ↦ (state i.1 i.2.val).isLt
    exact GroupSFM.Machine.Small.const 0
  refine count.fold start store fun _ l _ current ↦ ?_
  have next := (data.pull l).get (i := fun i ↦ state i.1 i.2.val) current
  exact next.congr fun i ↦ by simp only [state,Function.iterate_succ_apply']

theorem pathsCode : PathsCode := by
  intro Ω E m T valid active bound data
  refine data.len.vec fun _ l v ↦ (data.len.pull l).mask fun _ k t ↦ ?_
  have parent := (data.pull (k.trans l)).get (i := fun i ↦ i.2) t
  have hit := (data.len.pull (k.trans l)).any
    (R := fun i j ↦ (T i.1.1).up^[j.val] i.1.2 = i.2) ?_
  · refine ((parent.eqFin t).neg.conj hit).iff fun i ↦ ?_
    rw [Set.mem_toFinset,traversal _ (valid _) (active _) (bound _)]
    rfl
  intro _ r j
  have loop := walkCode (v := fun i ↦ i.1.1.2) (data.pull (r.trans (k.trans l)))
    ((v.pull k).pull r) j
  exact loop.eqFin (t.pull r)

end GroupOptimization.GeneralDeltaIP.ForestCode

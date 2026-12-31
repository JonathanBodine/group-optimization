import GeneralDeltaChallenges.StarLists
import GeneralDeltaIP.StarFilter.Results
import GeneralDeltaIP.StarBudget.Results

/-! # Repeated filtering with disjoint deletion sets -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset
open scoped Classical

theorem filterTrial : Filter := filter_of spending improve

theorem repeatTrials : Repeat := by
  intro E V _ _ D k L W cap close Y h
  induction h with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨A,prev⟩ := ih
    obtain ⟨T,dis,bound,pass⟩ := filterTrial L W cap close Y (removed A)
    let C : Fin (h+1) → Finset V := Fin.cons T A
    have head : C 0 = T := Fin.cons_zero ..
    have tail (i : Fin h) : C i.succ = A i := Fin.cons_succ ..
    have sep (i : Fin h) : Disjoint T (A i) :=
      dis.mono_right (fun v hv ↦ mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
    have sub : removed A ∪ T ⊆ removed C := by
      intro v hv
      apply mem_biUnion.mpr
      rcases mem_union.mp hv with old | fresh
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp old
        exact ⟨i.succ,mem_univ _,by rwa [tail]⟩
      exact ⟨0,mem_univ _,by rwa [head]⟩
    refine ⟨C,?_,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [head,tail]; exact sep j
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [head,tail]; exact (sep i).symm
        | succ j =>
          rw [tail,tail]
          exact prev.apart (fun eq ↦ ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact bound
      | succ j => rw [tail]; exact prev.small j
    intro i v hv
    have out : v ∉ removed A ∪ T := fun h ↦ hv (sub h)
    cases i using Fin.cases with
    | zero => rw [head]; exact pass v out
    | succ j =>
      rw [tail]
      exact prev.pass j v (fun h ↦ out (mem_union.mpr (Or.inl h)))

end GroupOptimization.GeneralDeltaIP.StarRepair

import GeneralDeltaChallenges.GridCells
import GeneralDeltaIP.GridSelect.Dual
import GeneralDeltaIP.WingCost.Basic

/-! # Choosing a binary expression for every outside column in the span -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {Y I C L : Set E} {e : E}

theorem mask_exists (out : e ∉ Y) (span : e ∈ hull U Y) :
    ∃ S ⊆ Y, Dep U (insert e S) := by
  let V := center (dual U) (insert e Y)ᶜ
  have rank : rk V {e} = 1 := by
    have a := nullity_add_dual_rank U (insert e Y)
    have b := nullity_add_dual_rank U Y
    have c := Outside.pin_rank (dual U) (insert e Y)ᶜ {e}
    have eq : {e} ∪ (insert e Y)ᶜ = Yᶜ := by
      ext i
      by_cases hi : i = e <;> simp [hi,out]
    rw [eq] at c
    change rk U (insert e Y) = rk U Y at span
    unfold nullity at a b
    rw [Set.ncard_insert_of_notMem out,span] at a
    have := Capacity.card U Y
    unfold V
    omega
  have live := rank_one_iff.mp rank
  rw [mem_hull] at live
  push Not at live
  obtain ⟨x,hx,nz⟩ := live
  have mem := Wing.mem_center_iff.mp hx.1
  refine ⟨activeOn Y x,fun _ m ↦ m.1,x,mem.1,?_⟩
  ext i
  simp only [activeOn,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_univ,true_and]
  by_cases hit : i = e
  · simp [hit,nz]
  by_cases hi : i ∈ Y
  · simp [hit,hi]
  simp [hit,hi,mem.2 i (by simp [hi,hit])]

theorem columnMasks : ColumnMasks := by
  intro E _ U Y I off span
  have get (e) (he : e ∈ I) := mask_exists (Set.disjoint_left.mp off.symm he) (span he)
  choose! M sub dep using get
  exact ⟨M,fun e he ↦ ⟨Set.disjoint_left.mp off.symm he,sub e he,dep e he⟩⟩

end GroupOptimization.GeneralDeltaIP.Grid

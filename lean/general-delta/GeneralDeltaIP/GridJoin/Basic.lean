import GeneralDeltaChallenges.GridLong
import GeneralDeltaIP.GridDepend.Results
import GeneralDeltaIP.GridCapacity.Results

/-! # Dependencies obtained by lifting a circuit -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Join

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {J D A S : Set E}

theorem minimal (low : rk U A < A.ncard) : ∃ J ⊆ A, Circuit U J := by
  let choices := {J : Set E | J ⊆ A ∧ rk U J < J.ncard}
  obtain ⟨J,⟨sub,dep⟩,least⟩ := Set.exists_min_image choices Set.ncard choices.toFinite
    ⟨A,Set.Subset.rfl,low⟩
  refine ⟨J,sub,dep,fun S strict ↦ le_antisymm (Capacity.card U S) ?_⟩
  by_contra! bad
  exact (Set.ncard_lt_ncard strict).not_ge (least S ⟨strict.1.trans sub,bad⟩)

theorem no_dep (ind : rk U D = D.ncard) (sub : S ⊆ D) (dep : Dep U S) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · rfl
  obtain ⟨C,cs,circ⟩ := dep.exists_circuit ne
  exact (circ.dep.ne (Capacity.sub_ind ind (cs.trans sub))).elim

/-- A dependent lift of a circuit is minimal when it uses an independent
subset of the pins. -/
theorem lift (circ : Circuit (center U A) J) (off : Disjoint J A)
    (sub : D ⊆ A) (ind : rk U D = D.ncard) (dep : Dep U (J ∪ D)) :
    Circuit U (J ∪ D) := by
  obtain ⟨C,cs,c⟩ := dep.exists_circuit (circ.nonempty.mono Set.subset_union_left)
  have out : C \ A ⊆ J := by
    rintro i ⟨hi,miss⟩
    exact (cs hi).resolve_right fun hd ↦ miss (sub hd)
  have ne : (C \ A).Nonempty := by
    by_contra empty
    have cd : C ⊆ D := fun i hi ↦ (cs hi).resolve_left fun hj ↦
      empty ⟨i,hi,Set.disjoint_left.mp off hj⟩
    exact c.dep.ne (Capacity.sub_ind ind cd)
  obtain ⟨B,bs,b⟩ := (c.dependency.pin A).exists_circuit ne
  have jc : J ⊆ C := by
    have jb : J ⊆ B := by
      by_contra miss
      exact b.dep.ne (circ.minimal _ ⟨bs.trans out,miss⟩)
    exact jb.trans (bs.trans Set.sdiff_subset)
  have only : (J ∪ D) \ C ⊆ D := fun i hi ↦ hi.1.resolve_left fun j ↦ hi.2 (jc j)
  have all := Set.sdiff_eq_empty.mp (no_dep ind only (dep.sdiff c.dependency cs))
  rwa [Set.Subset.antisymm all cs]

end GroupOptimization.GeneralDeltaIP.Grid.Join

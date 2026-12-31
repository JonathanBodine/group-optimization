import GeneralDeltaChallenges.GridLayers
import GeneralDeltaIP.GridPoints.Results
import GeneralDeltaIP.GridCapacity.Results
import GeneralDeltaIP.GridBase.Basic

/-! # Pinning inside the bottom flat of a spanning ladder -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Height

open Mark Block Relations

variable {E : Type} [Fintype E] {U : Space E} {F : ℕ → Set E}
    {P Q D : Set E} {t i : ℕ}

theorem pinned_rank (U : Space E) (sub : D ⊆ P) :
    rk (center U D) P + rk U D = rk U P := by
  rw [Outside.pin_rank,Set.union_eq_self_of_subset_right sub]

theorem pinned_flat (flat : Flat U P) (sub : D ⊆ P) : Flat (center U D) P := by
  rw [Flat,hull_center,Set.union_eq_self_of_subset_right sub]
  exact flat

theorem pinned_layer (step : Layer U P Q) (sub : D ⊆ P) : Layer (center U D) P Q := by
  have total := pinned_rank U (sub.trans step.sub)
  refine ⟨pinned_flat step.low sub,pinned_flat step.high (sub.trans step.sub),step.sub,?_,?_⟩
  · have := pinned_rank U sub
    have := step.rise
    omega
  have inc : Q \ P ⊆ (Q \ P) ∪ D := Set.subset_union_left
  have high := Linking.mono U (Set.union_subset (show Q \ P ⊆ Q from Set.sdiff_subset)
    (sub.trans step.sub))
  have low := Linking.mono U inc
  rw [step.span] at low
  have := Outside.pin_rank U D (Q \ P)
  omega

omit [Fintype E] in
theorem at_index (lad : Ladder U F t) (le : i ≤ t) :
    F 0 ⊆ F i ∧ Flat U (F i) ∧ rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => exact ⟨Set.Subset.rfl,lad.start,rfl⟩
  | succ i ih =>
    obtain ⟨sub,_,dim⟩ := ih (by omega)
    have layer := lad.step i le
    exact ⟨sub.trans layer.sub,layer.high,by rw [layer.rise,dim]; omega⟩

theorem pinned (lad : Ladder U F t) (sub : D ⊆ F 0) : Ladder (center U D) F t :=
  ⟨pinned_flat lad.start sub,fun i lt ↦
    pinned_layer (lad.step i lt) (sub.trans (at_index lad lt.le).1)⟩

omit [Fintype E] in
theorem tail (lad : Ladder U F t) (le : i ≤ t) :
    Ladder U (fun j ↦ F (i+j)) (t-i) :=
  ⟨(at_index lad le).2.1,fun j lt ↦ lad.step (i+j) (by omega)⟩

theorem normalize {b : ℕ} (U : Space E) (P : Set E) (low : b ≤ rk U P) :
    ∃ D ⊆ P, rk (center U D) P = b := by
  obtain ⟨A,sub,_,span,ind⟩ := rank_extend U ∅ P
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  obtain ⟨D,ds,num⟩ := Set.exists_subset_card_eq (show rk U P - b ≤ A.ncard by omega)
  have dim := Capacity.sub_ind ind ds
  have eq := pinned_rank U (ds.trans sub)
  exact ⟨D,ds.trans sub,by omega⟩

end GroupOptimization.GeneralDeltaIP.Grid.Height

import GeneralDeltaIP.AstraRegular.Tree

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree

open Set BinaryMatroids TableauTests
open scoped Classical symmDiff
open private isCycle_ground from GroupOptimization.Matroid.Sums

variable {α : Type} [Fintype α] {F G M : Matroid α} {k h : ℕ}

set_option maxHeartbeats 800000 in
private theorem inherit_port (s : Splice k F G M) {D : Set α} (p : Port F D h)
    (sub : D ⊆ F.E \ G.E) : Port M D h := by
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  have ground : M.E = X ∪ Y := by rw [s.2.2.2.2.1,symmDiff_def]; dsimp [X,Y,S]; tauto_set
  have dx : D ⊆ X := by dsimp [X,S]; tauto_set
  have dm : D ⊆ M.E := dx.trans (ground.symm ▸ subset_union_left)
  obtain ⟨_,_,total,ranked⟩ := (sum_side s).1
  have indep {T : Set α} (u : T ⊆ D) : M.Indep T ↔ F.Indep T := by
    rw [indep_iff_rank,indep_iff_rank,(ranked T (u.trans dx)).1]
  refine ⟨dm,?_,?_⟩
  · have hf : F.E \ D = (X \ D) ∪ S := by dsimp [X,S] at *; tauto_set
    have hm : M.E \ D = (X \ D) ∪ Y := by rw [ground]; dsimp [X,Y,S] at *; tauto_set
    have dualF := rank_dual F p.1
    rw [indep_iff_rank.mp p.2.1,hf] at dualF
    have dualM := rank_dual M dm
    rw [hm] at dualM
    have hr := (ranked D dx).2.1
    apply indep_iff_rank.mpr
    dsimp [X,Y,S] at *
    omega
  rcases p.2.2 with a|⟨a,b,c⟩|⟨a,b,c⟩
  · exact .inl a
  · exact .inr (.inl ⟨a,b,(indep Subset.rfl).mpr c⟩)
  refine .inr (.inr ⟨a,b,Matroid.isCircuit_iff_forall_ssubset.mpr
    ⟨⟨fun t ↦ c.dep.not_indep ((indep Subset.rfl).mp t),dm⟩,?_⟩⟩)
  exact fun {_} t ↦ (indep t.1).mpr (c.ssubset_indep t)

theorem Branch.valid {L : Set (Set α × ℕ)} (b : Branch M L) :
    Binary M ∧ ∀ p ∈ L, Port M p.1 p.2 := by
  induction b with
  | bag binary ports => exact ⟨binary,ports⟩
  | @join F G M L R h _ _ left right matching binary f g =>
    have s : Splice h F G M :=
      ⟨f.1,g.1,f.2 _ (mem_insert ..),g.2 _ (mem_insert ..),matching⟩
    refine ⟨binary,?_⟩
    intro p hp
    rcases hp with a|a
    · exact inherit_port s (f.2 _ (mem_insert_of_mem _ a)) (left p a)
    exact inherit_port (swap_sum s) (g.2 _ (mem_insert_of_mem _ a)) (right p a)

set_option maxHeartbeats 1500000 in
theorem sides : Sides := by
  intro α _ F G M k bf bg matched S
  have f := bf.valid
  have g := bg.valid
  have a : Port F S k := f.2 _ (mem_singleton _)
  have b : Port G S k := g.2 _ (mem_singleton _)
  have s : Splice k F G M := ⟨f.1,g.1,a,b,matched⟩
  refine ⟨?_,port_traces f.1 a,port_traces g.1 b,?_⟩
  · intro L R hl hr
    rw [matched.2]
    constructor
    · rintro ⟨U,V,u,v,eq,e⟩
      have uf := isCycle_ground u
      have vg := isCycle_ground v
      rw [symmDiff_def] at e
      change U ∩ S = V ∩ S at eq
      refine ⟨U ∩ S,inter_subset_right,?_,?_⟩
      · rw [show L ∪ (U ∩ S) = U by dsimp [S] at *; tauto_set]
        exact u
      rw [show R ∪ (U ∩ S) = V by dsimp [S] at *; tauto_set]
      exact v
    rintro ⟨D,d,u,v⟩
    refine ⟨_,_,u,v,?_,?_⟩
    · dsimp [S] at *
      tauto_set
    rw [symmDiff_def]
    dsimp [S] at *
    tauto_set
  obtain ⟨_,_,_,ranked⟩ := (sum_side s).1
  rw [(ranked (F.E \ S) Subset.rfl).2.2,← (port_size a).2,(connectivityLaws F S a.1).1]
  unfold connectivity
  rw [(sum_side s).1.2.1]
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree

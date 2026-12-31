import GeneralDeltaIP.TerminalPrune.Basic

/-! # Pruning a strict Hall family to pairs -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open scoped Classical

namespace Pruning

variable {V : Type} [Fintype V] {U : Set V} {N : V → Set V} {u : V}

/-- In a minimal tight set containing u, every essential neighbor of u is private. -/
theorem degree (slack : Slack U N) (hu : u ∈ U)
    (essential : ∀ v ∈ N u, ¬ Slack U (CutArc N u v)) : (N u).ncard = 2 := by
  have lower : 2 ≤ (N u).ncard := by
    have eq : hood N {u} = N u := by ext; simp [hood]
    have le := slack {u} (Set.singleton_subset_iff.mpr hu) (Set.singleton_nonempty _)
    rwa [eq, Set.ncard_singleton] at le
  have pos : 0 < (N u).ncard := by omega
  obtain ⟨v, hv⟩ := (Set.ncard_pos (N u).toFinite).mp pos
  let F := {X : Set V | X ⊆ U ∧ u ∈ X ∧ (hood N X).ncard = X.ncard + 1}
  obtain ⟨Y, ys, yu, yt, _⟩ := witness slack (essential v hv)
  obtain ⟨X, ⟨xs, xu, xt⟩, least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨Y, ys, yu, yt⟩
  have priv (w) (hw : w ∈ N u) (x) (hx : x ∈ X) (hit : w ∈ N x) : x = u := by
    obtain ⟨Z, zs, zu, zt, unique⟩ := witness slack (essential w hw)
    have ti := tight_inter slack xs zs ⟨u,xu,zu⟩ xt zt
    have eq : X ∩ Z = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least _ ⟨Set.inter_subset_left.trans xs, ⟨xu,zu⟩, ti⟩)
    exact unique x ((show x ∈ X ∩ Z from eq.symm ▸ hx).2) hit
  have alone : X ⊆ {u} := by
    intro x hx
    by_contra ne
    have low := slack (X \ {u}) (Set.sdiff_subset.trans xs) ⟨x,hx,ne⟩
    have dis : Disjoint (N u) (hood N (X \ {u})) := by
      apply Set.disjoint_left.mpr
      rintro w hw ⟨y,hy,hit⟩
      exact hy.2 (priv w hw y hy.1 hit)
    have incl : N u ∪ hood N (X \ {u}) ⊆ hood N X := by
      rintro w (hw | ⟨y,hy,hit⟩)
      · exact ⟨u,xu,hw⟩
      exact ⟨y,hy.1,hit⟩
    have upper := Set.ncard_le_ncard incl
    rw [Set.ncard_union_eq dis] at upper
    rw [Set.ncard_sdiff_singleton_of_mem xu] at low
    omega
  have eq := Set.Subset.antisymm alone (Set.singleton_subset_iff.mpr xu)
  rw [eq, Set.ncard_singleton, show hood N {u} = N u by ext; simp [hood]] at xt
  exact xt

end Pruning

theorem prune : Prune := by
  intro V _ U N slack
  let F := {L : V → Set V | Thin U N L}
  have init : N ∈ F := ⟨fun _ _ ↦ Set.Subset.rfl, slack⟩
  obtain ⟨L, thin, least⟩ := Set.exists_min_image F
    (fun L ↦ ∑ x, (L x).ncard) F.toFinite ⟨N,init⟩
  refine ⟨L, thin, fun u hu ↦ Pruning.degree thin.2 hu ?_⟩
  intro v hv ok
  have sub (x) : CutArc L u v x ⊆ L x := by
    unfold CutArc
    split
    · exact Set.sdiff_subset
    exact Set.Subset.rfl
  have better := least (CutArc L u v) ⟨fun x hx ↦ (sub x).trans (thin.1 x hx), ok⟩
  apply better.not_gt
  apply Finset.sum_lt_sum (fun x _ ↦ Set.ncard_le_ncard (sub x))
  refine ⟨u,Finset.mem_univ _,Set.ncard_lt_ncard ⟨sub u, ?_⟩⟩
  intro incl
  have h := incl hv
  simp [CutArc] at h

end GroupOptimization.GeneralDeltaIP.Terminal

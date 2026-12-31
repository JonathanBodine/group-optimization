import GeneralDeltaChallenges.TerminalSlack

/-! # Tight neighborhoods witnessing the necessity of a single arc -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Pruning

variable {V : Type} [Fintype V] {U X Y : Set V} {N : V → Set V} {u v : V}

theorem witness (slack : Slack U N) (bad : ¬ Slack U (CutArc N u v)) :
    ∃ X ⊆ U, u ∈ X ∧ (hood N X).ncard = X.ncard + 1 ∧
      ∀ x ∈ X, v ∈ N x → x = u := by
  classical
  unfold Slack at bad
  push Not at bad
  obtain ⟨X, sub, ne, low⟩ := bad
  have high := slack X sub ne
  have miss : ¬ hood N X ⊆ hood (CutArc N u v) X :=
    fun le ↦ low.not_ge (high.trans (Set.ncard_le_ncard le))
  have inc : hood N X ⊆ insert v (hood (CutArc N u v) X) := by
    rintro y ⟨x, hx, hy⟩
    by_cases eq : y = v
    · exact .inl eq
    refine .inr ⟨x, hx, ?_⟩
    by_cases same : x = u <;> simp [CutArc, same, eq] at hy ⊢ <;> exact hy
  have bound := (Set.ncard_le_ncard inc).trans (Set.ncard_insert_le ..)
  obtain ⟨y, hy, out⟩ := Set.not_subset.mp miss
  obtain rfl : y = v := (inc hy).resolve_right out
  have priv (x) (hx : x ∈ X) (hm : y ∈ N x) : x = u := by
    by_contra diff
    exact out ⟨x, hx, by simpa [CutArc, diff] using hm⟩
  obtain ⟨x,hx,hm⟩ := hy
  exact ⟨X, sub, priv x hx hm ▸ hx, by omega, priv⟩

theorem tight_inter (slack : Slack U N) (xs : X ⊆ U) (ys : Y ⊆ U)
    (ne : (X ∩ Y).Nonempty) (tx : (hood N X).ncard = X.ncard + 1)
    (ty : (hood N Y).ncard = Y.ncard + 1) :
    (hood N (X ∩ Y)).ncard = (X ∩ Y).ncard + 1 := by
  have eq : hood N (X ∪ Y) = hood N X ∪ hood N Y := by
    ext i
    simp only [hood, Set.mem_ofPred_eq, Set.mem_union]
    grind
  have sub : hood N (X ∩ Y) ⊆ hood N X ∩ hood N Y := by
    rintro i ⟨x, hx, hi⟩
    exact ⟨⟨x,hx.1,hi⟩, ⟨x,hx.2,hi⟩⟩
  have lo := slack _ (Set.inter_subset_left.trans xs) ne
  have hi := slack _ (Set.union_subset xs ys)
    (ne.mono (Set.inter_subset_left.trans Set.subset_union_left))
  rw [eq] at hi
  have a := Set.ncard_le_ncard sub
  have b := Set.ncard_union_add_ncard_inter X Y
  have c := Set.ncard_union_add_ncard_inter (hood N X) (hood N Y)
  omega

end GroupOptimization.GeneralDeltaIP.Terminal.Pruning

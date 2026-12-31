import GeneralDeltaChallenges.GridLevels

/-! # Distinguishing incident edges

A minimum cover of all neighbors consists of incident edges with
private witnesses. This suffices locally for the degree bound, without
restricting the collection of edges at any other vertex.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Incidence

open scoped Classical

variable {T : Type} [Fintype T] {F : Set (Set T)} {k : ℕ}

private theorem cover_size (P : Set (Set T)) (small : ∀ D ∈ P, D.ncard ≤ k) :
    (⋃₀ P).ncard ≤ k * P.ncard := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert D P fresh _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.mul_succ,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small D (Set.mem_insert _ _))
      (ih (fun C c ↦ small C (Set.mem_insert_of_mem _ c))))

theorem incident (v : T) (small : ∀ D ∈ F, D.ncard ≤ k)
    (many : k^2 < (adjacentTypes F v).ncard) :
    ∃ (D : Fin (k+1) → Set T) (u : Fin (k+1) → T),
      (∀ i, D i ∈ F) ∧ (∀ i, v ∈ D i) ∧ (∀ i, u i ∈ D i) ∧
        ∀ i j, u i ∈ D j → i = j := by
  let candidates := {P : Set (Set T) | P ⊆ {D ∈ F | v ∈ D} ∧ adjacentTypes F v ⊆ ⋃₀ P}
  have existsCover : candidates.Nonempty := by
    refine ⟨{D ∈ F | v ∈ D},Set.Subset.rfl,?_⟩
    rintro x ⟨_,D,d,hv,hx⟩
    exact ⟨D,⟨d,hv⟩,hx⟩
  obtain ⟨P,⟨sub,cov⟩,least⟩ := Set.exists_min_image candidates Set.ncard
    candidates.toFinite existsCover
  have enough : k+1 ≤ P.ncard := by
    by_contra! few
    have bd := cover_size P (k := k) (fun D d ↦ small D (sub d).1)
    rw [pow_two] at many
    exact many.not_ge ((Set.ncard_le_ncard cov).trans (bd.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ few))))
  have witness (D : Set T) (d : D ∈ P) : ∃ u ∈ D, ∀ B ∈ P, u ∈ B → D = B := by
    have miss : ¬ adjacentTypes F v ⊆ ⋃₀ (P \ {D}) := by
      intro cover
      have bound := least (P \ {D}) ⟨Set.sdiff_subset.trans sub,cover⟩
      rw [Set.ncard_sdiff_singleton_of_mem d] at bound
      omega
    obtain ⟨u,hu,out⟩ := Set.not_subset.mp miss
    have unique (B : Set T) (b : B ∈ P) (ub : u ∈ B) : D = B := by
      by_contra ne
      exact out ⟨B,⟨b,Ne.symm ne⟩,ub⟩
    obtain ⟨B,b,ub⟩ := cov hu
    exact ⟨u,by rw [unique B b ub]; exact ub,unique⟩
  obtain ⟨Q,inc,size⟩ := Set.exists_subset_card_eq enough
  let g := (Fintype.equivFinOfCardEq
    (show Fintype.card Q = k+1 by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  have mem (i) := inc (g i).property
  choose u hit uniq using fun i ↦ witness _ (mem i)
  exact ⟨fun i ↦ (g i).val,u,fun i ↦ (sub (mem i)).1,fun i ↦ (sub (mem i)).2,hit,
    fun i j h ↦ g.injective (Subtype.ext (uniq i _ (mem j) h))⟩

end GroupOptimization.GeneralDeltaIP.Grid.Incidence

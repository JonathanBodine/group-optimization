import GeneralDeltaChallenges.SignedCollapse
import GeneralDeltaIP.SignedPaths.Results

/-! # Finding a path with both endpoint branches intact -/

namespace GroupOptimization.GeneralDeltaIP.Signed

open scoped Classical

variable {I V : Type}

theorem touched [Fintype I] [Fintype V] (C : I → Set V)
    (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (H : Set V) :
    {i | ¬ Disjoint (C i) H}.ncard ≤ H.ncard := by
  let T := {i | ¬ Disjoint (C i) H}
  have hit (i : T) : ∃ v : H, v.val ∈ C i.val := by
    obtain ⟨v,hv,mem⟩ := Set.not_disjoint_iff.mp i.property
    exact ⟨⟨v,mem⟩,hv⟩
  choose f inside using hit
  have inj : Function.Injective f := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (inside i) (same.symm ▸ inside j)
  simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using
    Fintype.card_le_of_injective f inj

theorem Rooted.intact {C : I → Set V} {r : I → V} [Fintype V] {G : Net V} {k : ℕ}
    (h : Rooted G C r) (S : Fin (4*k) → Set V)
    (odd : ∀ i, Odd G (Set.range r) (S i))
    (apart : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (H : Set V) (few : H.ncard < 2*k) :
    ∃ i x y, Path G (r x) (r y) 1 (S i) ∧ Disjoint (S i) H ∧
      Disjoint (C x) H ∧ Disjoint (C y) H := by
  have ends (i) : ∃ x y, Path G (r x) (r y) 1 (S i) := by
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,p⟩ := odd i
    exact ⟨x,y,p⟩
  choose x y path using ends
  let B (i) := C (x i) ∪ C (y i)
  have separate : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    have dis (u v) (hu : r u ∈ S i) (hv : r v ∈ S j) : Disjoint (C u) (C v) :=
      h.apart fun eq ↦ Set.disjoint_left.mp (apart ne) hu (eq.symm ▸ hv)
    have left := dis _ _ (path i).left (path j).left
    have right := dis _ _ (path i).right (path j).right
    exact Disjoint.sup_left (Disjoint.sup_right left (dis _ _ (path i).left (path j).right))
      (Disjoint.sup_right (dis _ _ (path i).right (path j).left) right)
  have good : ∃ i, Disjoint (S i) H ∧ Disjoint (B i) H := by
    by_contra none
    have cover : (Set.univ : Set (Fin (4*k))) ⊆
        {i | ¬ Disjoint (S i) H} ∪ {i | ¬ Disjoint (B i) H} := by
      intro i _
      by_cases clean : Disjoint (S i) H
      · exact .inr fun clear ↦ none ⟨i,clean,clear⟩
      exact .inl clean
    have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (touched S apart H) (touched B separate H)))
    rw [Set.ncard_univ,Nat.card_fin] at bound
    omega
  obtain ⟨i,clean,clear⟩ := good
  exact ⟨i,x i,y i,path i,clean,clear.mono_left Set.subset_union_left,
    clear.mono_left Set.subset_union_right⟩

end GroupOptimization.GeneralDeltaIP.Signed

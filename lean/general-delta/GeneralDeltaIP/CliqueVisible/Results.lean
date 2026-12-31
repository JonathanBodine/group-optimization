import GeneralDeltaIP.CliqueVisible.Pair

/-! # Visibility of the folded components -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

namespace VisibleComponents

variable {E M : Type} {A : Space E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {R Y : Set M} {i j : E}

/-- The indicator of an old cell that has no exterior contact preserves the fold.
By minimality, a component meeting this cell stays inside it. -/
theorem contained (split : Independent A tag) (sub : boundary A tag f j ⊆ R)
    (pieces : Pieces (fold A f (R ∪ Y)ᶜ) t) (hit : ∃ e, t e = i ∧ tag e = j) :
    t ⁻¹' {i} ⊆ tag ⁻¹' {j} := by
  obtain ⟨e,rfl,rfl⟩ := hit
  let X := fold A f (R ∪ Y)ᶜ
  let D := tag ⁻¹' {tag e}
  let S := t ⁻¹' {t e}
  have closed : ClosedOn X D := by
    intro y hy
    have old := project split (tag e) hy.1
    refine ⟨old.1,LinearMap.mem_ker.mpr ?_⟩
    funext u
    change f (D.indicator y) u = 0
    by_contra nz
    exact u.property (.inl (sub ⟨_,⟨_,old,rfl⟩,nz⟩))
  have both : ClosedOn X (S ∩ D) := by
    intro y hy
    have eq : (S ∩ D).indicator y = S.indicator (D.indicator y) := by
      funext z
      by_cases hz : z ∈ S <;> by_cases hd : z ∈ D <;> simp [hz,hd]
    rw [eq]
    exact pieces.1 {t e} _ (closed y hy)
  have eq := (pieces.2 e).2.2 (S ∩ D) Set.inter_subset_left ⟨e,rfl,rfl⟩ both
  exact eq.symm.subset.trans Set.inter_subset_right

end VisibleComponents

open VisibleComponents in
theorem visibleComponents : VisibleComponents := by
  intro E M _ _ k l U A W Q tag t f g R Y disp dis clear through pieces focus
  let X := fold A f (R ∪ Y)ᶜ
  refine ⟨pieces,dis,?_,fun x hx ↦ disp.cells.2.1 x hx.1,?_,?_,?_⟩
  · intro x hx u hu
    by_contra out
    exact hu (congrFun (LinearMap.mem_ker.mp hx.2) ⟨u,out⟩)
  · intro i
    rcases (sees X t f R i).subsingleton_or_nontrivial with small | many
    · exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
    obtain ⟨j,_,sub,_⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i many
    exact (Set.ncard_le_ncard (sub.trans Set.inter_subset_left)).trans (disp.boundary_small j)
  · intro i x elem u hu v hv ne nu nv
    exact traversal disp focus through elem hu hv ne nu nv
  intro i many x hx
  have rich : (sees X t f R i).Nontrivial :=
    (sees X t f R i).subsingleton_or_nontrivial.resolve_left
      (fun h ↦ (show 1 < 3 by decide).not_ge (many.trans (Set.ncard_le_one_iff_subsingleton.mpr h)))
  obtain ⟨j,parent,sub,_⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i rich
  have eq := Set.eq_of_subset_of_ncard_le (sub.trans Set.inter_subset_left)
    ((disp.boundary_small j).trans many)
  have inside : boundary A tag f j ⊆ R := eq.symm.subset.trans Set.inter_subset_right
  have inc := contained disp.cells.1 inside pieces parent.1
  have old : x ∈ privateSpace A tag j :=
    Pair.mem_onSet.mpr ⟨hx.1.1,(Pair.mem_onSet.mp hx).2.trans inc⟩
  exact ⟨fun _ h ↦ inside ⟨_,⟨_,old,rfl⟩,h⟩,
    clear.whole j (eq ▸ rich.nonempty) inside x old⟩

end GroupOptimization.GeneralDeltaIP.Clique

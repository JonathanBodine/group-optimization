import GeneralDeltaIP.GroupShort.Clear
import GeneralDeltaIP.GroupLaws.Bump
import GeneralDeltaIP.Pair.Cells

/-! # A short representative of the new coset

After pinning the old nonrepresentatives, the enlarged section strictly
contains a clean section of maximum dimension. A word witnessing failure
of cleanliness must belong to the new coset.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Function

theorem shortLift : ShortLift := by
  intro E M I _ _ _ T L s r g C y even maximum grp more
  choose f act inv using grp.cover
  have rep : Reps L g f := ⟨act,inv⟩
  obtain ⟨_,clean,rank,_⟩ := representatives T L s r g C grp f rep
  let S := Set.range f ∪ (active L)ᶜ
  let H := restricted L (Set.range f)
  let B := restricted (bump L y) S
  have sec : Section T B := more.2.2.pin _
  have sub : H ≤ B := by
    intro x hx
    obtain ⟨mem,supp⟩ := mem_restricted.mp hx
    exact mem_restricted.mpr ⟨mem_bump.mpr (.inl mem),supp.trans Set.subset_union_left⟩
  have bad : ¬ Clean B := by
    intro good
    have bound := (maximum.2 B sec good).1
    have eq : H = B := Submodule.eq_of_le_of_finrank_le sub (bound.trans_eq rank.symm)
    obtain ⟨u,hu,supp⟩ := Short.clear grp rep y
    have mem : y-u ∈ B := mem_restricted.mpr
      ⟨(bump L y).sub_mem (bump_mem L y) (mem_bump.mpr (.inl hu)),supp⟩
    rw [← eq] at mem
    exact more.2.1 (sub_add_cancel y u ▸ L.add_mem (mem_restricted.mp mem).1 hu)
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,hx,nz,lt⟩ := bad
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two (even x (sec.le hx)) (by omega)
  obtain ⟨mem,supp⟩ := mem_restricted.mp hx
  rcases mem_bump.mp mem with old | ⟨u,hu,rfl⟩
  · have inside : x ∈ H := by
      refine mem_restricted.mpr ⟨old,fun a ha ↦ ?_⟩
      exact (supp ha).resolve_right fun dead ↦ dead (grp.mark old ha)
    exact (lt.not_ge (clean x inside nz)).elim
  exact ⟨u,hu,small⟩

end GroupOptimization.GeneralDeltaIP.Relations

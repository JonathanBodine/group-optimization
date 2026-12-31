import GeneralDeltaChallenges.CliqueInner
import GeneralDeltaIP.CliqueClearRegion.Basic

/-! # Retaining precisely the centers with two public contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Signed
open scoped Classical

namespace Interior

variable {M C : Type} {T : C → Set M} {B S : Set (M ⊕ C)} {Y R : Set M}
    {i : C} {x y : M ⊕ C} {a : ZMod 2}

theorem many (live : (inners T R i).Nonempty) : (T i ∩ R).Nontrivial := by
  by_contra none
  simp [inners,none] at live

theorem inside (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (live : (inners T (publicPart B) i).Nonempty) : Sum.inr i ∈ B := by
  obtain ⟨u,⟨tu,hu⟩,v,⟨tv,hv⟩,ne⟩ := many live
  exact ClearRegion.center_mem sub closed hu hv tu tv ne

theorem contact (path : Signed.Path (stars T) (.inr i) y a S) (ne : Sum.inr i ≠ y) :
    ∃ u ∈ T i, Sum.inl u ∈ S := by
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (ne rfl).elim
  | @step _ z _ _ _ _ _ adj _ tail =>
    cases z with
    | inl u => exact ⟨u,adj.1,Set.mem_insert_of_mem _ tail.left⟩
    | inr => exact False.elim adj

/-- At an internal center the two halves of the path leave through
different contacts, since they intersect only at the center. -/
theorem internal (path : Signed.Path (stars T) x y a S) (sub : S ⊆ B)
    (hit : Sum.inr i ∈ S) (left : Sum.inr i ≠ x) (right : Sum.inr i ≠ y) :
    (inners T (publicPart B) i).Nonempty := by
  obtain ⟨_,_,L,R,p,q,union,meet,_⟩ := path.split hit
  obtain ⟨u,hu,ul⟩ := contact p.reverse left
  obtain ⟨v,hv,vr⟩ := contact q right
  have ne : u ≠ v := by
    rintro rfl
    have bad : Sum.inl u ∈ L ∩ R := ⟨ul,vr⟩
    simp [meet] at bad
  rw [← union] at sub
  have pu : u ∈ publicPart B := sub (.inl ul)
  have pv : v ∈ publicPart B := sub (.inr vr)
  have two : (T i ∩ publicPart B).Nontrivial := ⟨u,⟨hu,pu⟩,v,⟨hv,pv⟩,ne⟩
  rw [inners,ite_eq_left two]
  exact ⟨u,hu,pu⟩

theorem edge (hx : x ∈ trimPart T B) (hy : y ∈ trimPart T B)
    (adj : (stars T).adj x y a) : (stars (inners T (publicPart B))).adj x y a := by
  have keep (i : C) (u : M) (hi : Sum.inr i ∈ trimPart T B)
      (hu : Sum.inl u ∈ trimPart T B) (tu : u ∈ T i) : u ∈ inners T (publicPart B) i := by
    rw [inners,ite_eq_left (many (show (inners T (publicPart B) i).Nonempty from hi.2))]
    exact ⟨tu,hu.1⟩
  cases x <;> cases y
  · exact False.elim adj
  · exact ⟨keep _ _ hy hx adj.1,trivial⟩
  · exact ⟨keep _ _ hx hy adj.1,trivial⟩
  exact False.elim adj

end Interior

theorem outsideUnique : OutsideUnique := by
  intro M C T Y B sub closed i j liveI liveJ v out vi vj
  by_contra ne
  have hi := Interior.inside sub closed liveI
  have hj := Interior.inside sub closed liveJ
  have left : (stars T).adj (.inr i) (.inl v) 0 := ⟨vi,trivial⟩
  have right : (stars T).adj (.inl v) (.inr j) 0 := ⟨vj,trivial⟩
  have path := Signed.Path.step left (by simp [ne]) (Signed.Path.edge right)
  have keep : (Sum.inl v : M ⊕ C) ∈ retained Y := by
    rintro ⟨u,hu,eq⟩
    exact out (.inr (Sum.inl.inj eq ▸ hu))
  have small := Set.insert_subset (sub hi) (Set.insert_subset keep
    (Set.singleton_subset_iff.mpr (sub hj)))
  exact out (.inl (closed _ hi _ hj _ _ path small (by simp)))

theorem innerClosure : InnerClosure := by
  intro M C T Y B _ closed
  refine ⟨?_,fun _ hx _ hy _ ↦ Interior.edge hx hy⟩
  intro x hx y hy a S path keep
  have sub := closed x hx.1 y hy.1 a S path keep
  rintro (u|i) hit
  · exact ⟨sub hit,trivial⟩
  by_cases left : Sum.inr i = x
  · exact left.symm ▸ hx
  by_cases right : Sum.inr i = y
  · exact right.symm ▸ hy
  exact ⟨sub hit,Interior.internal path sub hit left right⟩

end GroupOptimization.GeneralDeltaIP.Clique

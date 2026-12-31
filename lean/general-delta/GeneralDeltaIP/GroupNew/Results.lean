import GeneralDeltaIP.GroupNew.Graph
import GeneralDeltaIP.GroupReps.Results

/-! # Two new marks require a lift vanishing on the old support

A representative section detecting an old coordinate would give,
after adjusting along the lift, a clean section of unchanged rank
with a strictly larger set of active marks.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Module
open scoped Classical

namespace FreshGraph

variable {E M : Type} [Fintype E] [Fintype M] {L H : Rel E M}
    {y : Bits (E ⊕ M)} {j : E ⊕ M}

theorem data (sub : H ≤ L) (clean : Clean H) (van : ∀ a ∈ active L, y (.inr a) = 0)
    (j : E ⊕ M) :
    Clean (H.map (adjust y j)) ∧
    finrank (ZMod 2) (H.map (adjust y j)) = finrank (ZMod 2) H := by
  have lower (x : Bits (E ⊕ M)) (hx : x ∈ H) (nx : x ≠ 0) :
      4 ≤ wt (marks E M (adjust y j x)) := by
    apply (clean x hx nx).trans
    refine Set.ncard_le_ncard ?_
    intro a ha
    change adjust y j x (.inr a) ≠ 0
    rw [old van _ (show a ∈ active L from ⟨x,sub hx,ha⟩)]
    exact ha
  constructor
  · rintro _ ⟨x,hx,rfl⟩ nz
    exact lower x hx (fun eq ↦ nz (by rw [eq,map_zero]))
  have inj : Injective ((adjust y j).domRestrict H) := by
    apply (injective_iff_map_eq_zero _).2
    intro x h
    apply Subtype.ext
    by_contra nx
    have bad := lower x.val x.property nx
    change adjust y j x.val = 0 at h
    simp [h,wt] at bad
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_domRestrict] at rank

omit [Fintype E] [Fintype M] in
theorem larger (sub : H ≤ L) (van : ∀ a ∈ active L, y (.inr a) = 0)
    {a : M} (ha : a ∉ active L) (ya : y (.inr a) ≠ 0) (hit : j ∈ live H) :
    active H ⊂ active (H.map (adjust y j)) := by
  constructor
  · rintro b ⟨x,hx,nz⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [old van _ (show b ∈ active L from ⟨x,sub hx,nz⟩)]
    exact nz
  obtain ⟨x,hx,nz⟩ := hit
  have zero : x (.inr a) = 0 := by_contra fun ne ↦ ha ⟨x,sub hx,ne⟩
  intro back
  obtain ⟨z,hz,ne⟩ := @back a ⟨_,⟨x,hx,rfl⟩,by simp [apply,zero,nz,ya]⟩
  exact ha ⟨z,sub hz,ne⟩

end FreshGraph

theorem twoNew : TwoNew := by
  intro E M I _ _ _ T L s r g C y a b mx grp more ha hb ab eq j hj
  by_contra nonzero
  have yj : y j = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _).resolve_left nonzero
  have van : ∀ i ∈ active L, y (.inr i) = 0 := by
    intro i hi
    by_contra hn
    have h : i ∈ support (marks E M y) := hn
    rw [eq,mem_pair] at h
    exact h.elim (fun e ↦ ha (e.1 ▸ hi)) (fun e ↦ hb (e.1 ▸ hi))
  have ya : a ∈ support (marks E M y) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ab⟩
  obtain ⟨f,rep,hit⟩ := coverSupport T L s r g C grp j hj
  obtain ⟨_,clean,rank,active_eq,_⟩ := representatives T L s r g C grp f rep
  have sub : restricted L (Set.range f) ≤ L := fun _ h ↦ (mem_restricted.mp h).1
  obtain ⟨ok,same⟩ := FreshGraph.data sub clean van j
  have le := (mx.2 _ (FreshGraph.sectioned more van yj _) ok).2 (same.trans rank)
  have lt := Set.ncard_lt_ncard (FreshGraph.larger sub van ha ya hit)
  rw [active_eq,Set.ncard_range_of_injective rep.inj,Nat.card_eq_fintype_card,grp.count] at lt
  exact lt.not_ge le

end GroupOptimization.GeneralDeltaIP.Relations

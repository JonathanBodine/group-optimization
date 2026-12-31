import GeneralDeltaChallenges.CliqueFocus
import GeneralDeltaIP.TerminalLoad.Basic

/-! # One old cell supplies all retained coordinates of a visible pair -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Finset

theorem findPrimary : FindPrimary := by
  intro E M _ A X tag t f R le split focus i pair
  have source {x : Bits E} (hx : x ∈ privateSpace X t i)
      {u : M} {j : E} (hit : f ((tag ⁻¹' {j}).indicator x) u ≠ 0) :
      ∃ e, t e = i ∧ tag e = j ∧ u ∈ boundary A tag f (tag e) := by
    let z := (tag ⁻¹' {j}).indicator x
    have hz : z ∈ privateSpace A tag j :=
      Pair.mem_onSet.mpr ⟨split {j} _ (le hx.1),Set.support_indicator_subset ..⟩
    have nz : z ≠ 0 := fun eq ↦ hit (by change f z u = 0; rw [eq,map_zero]; rfl)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nz
    have tagEq : tag e = j := (Pair.mem_onSet.mp hz).2 he
    have inside : e ∈ tag ⁻¹' {j} := tagEq
    have live : e ∈ support x := fun h ↦ he ((Set.indicator_of_mem inside x).trans h)
    exact ⟨e,(Pair.mem_onSet.mp hx).2 live,tagEq,tagEq.symm ▸
      (show u ∈ boundary A tag f j from ⟨_,⟨z,hz,rfl⟩,hit⟩)⟩
  have supply (u) (hu : u ∈ sees X t f R i) :
      ∃ e, t e = i ∧ u ∈ boundary A tag f (tag e) ∩ R := by
    obtain ⟨⟨_,⟨x,hx,rfl⟩,nz⟩,mem⟩ := hu
    have hit : ∃ j, f ((tag ⁻¹' {j}).indicator x) u ≠ 0 := by
      by_contra! zero
      apply nz
      rw [← Terminal.sum_pieces tag x,map_sum,Finset.sum_apply]
      exact sum_eq_zero fun j _ ↦ zero j
    obtain ⟨j,hj⟩ := hit
    obtain ⟨e,ei,_,live⟩ := source hx hj
    exact ⟨e,ei,live,mem⟩
  obtain ⟨u,hu,v,hv,ne⟩ := pair
  obtain ⟨e,ei,eu⟩ := supply u hu
  obtain ⟨d,di,dv⟩ := supply v hv
  have same := focus e d (ei.trans di.symm) u eu v dv ne
  have unique (a) (ai : t a = i) (hit : (boundary A tag f (tag a) ∩ R).Nonempty) :
      tag a = tag e := by
    obtain ⟨b,hb⟩ := hit
    by_cases eq : b = u
    · subst b
      exact (focus a d (ai.trans di.symm) u hb v dv ne).trans same.symm
    exact focus a e (ai.trans ei.symm) b hb u eu eq
  refine ⟨tag e,⟨⟨e,ei,rfl⟩,unique⟩,?_,?_⟩
  · intro b hb
    obtain ⟨a,ai,mem⟩ := supply b hb
    rwa [unique a ai ⟨b,mem⟩] at mem
  intro x hx b hb
  conv => lhs; rw [← Terminal.sum_pieces tag x,map_sum,Finset.sum_apply]
  apply sum_eq_single_of_mem (tag e) (mem_univ _)
  intro j _ diff
  by_contra nz
  obtain ⟨a,ai,aj,live⟩ := source hx nz
  exact diff (aj.symm.trans (unique a ai ⟨b,live,hb⟩))

end GroupOptimization.GeneralDeltaIP.Clique

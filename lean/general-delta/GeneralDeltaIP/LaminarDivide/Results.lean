import GeneralDeltaChallenges.LaminarDivide

/-! # Refinement by the readings of a sample -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations
open scoped Classical

/-- Each surviving column belongs to the child indexed by its readings.
Two children meeting it have the same parent and the same index. -/
theorem division : Division := by
  intro I J _ _ f m n p P dis
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨A,ha,z,rfl,_⟩ _ ⟨B,hb,w,rfl,_⟩ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ab : A = B := by_contra fun diff ↦
      Set.disjoint_left.mp (dis ha hb diff) hx.1 hy.1
    have zw : z = w := funext fun i ↦ (hx.2.2 i).symm.trans (hy.2.2 i)
    exact ne (by rw [ab,zw])
  · let F (t : Set I × Bits (Fin m)) := child p t.1 t.2
    have sub : divide p P ⊆ F '' (P ×ˢ Set.univ) := by
      rintro _ ⟨A,ha,z,rfl,_⟩
      exact ⟨(A,z),⟨ha,Set.mem_univ _⟩,rfl⟩
    refine ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans_eq ?_
    rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
  ext x
  constructor
  · rintro ⟨_,⟨A,ha,z,rfl,_⟩,hx⟩
    exact ⟨Set.mem_sUnion.mpr ⟨A,ha,hx.1⟩,hx.2.1⟩
  rintro ⟨⟨A,ha,hx⟩,out⟩
  let z := fun i ↦ f (p.row i) x
  have hit : x ∈ child p A z := ⟨hx,out,fun _ ↦ rfl⟩
  exact Set.mem_sUnion.mpr ⟨_,⟨A,ha,z,rfl,x,hit⟩,hit⟩

theorem refineStep : RefineStep := by
  intro I J _ _ f m n p R P
  refine ⟨Set.sdiff_subset,?_⟩
  rintro _ ⟨A,ha,z,rfl,_⟩
  refine ⟨⟨A,ha,fun _ h ↦ h.1⟩,?_⟩
  intro i hi
  obtain ⟨a,rfl⟩ : i ∈ Set.range p.row := by_contra fun out ↦ hi.2 ⟨hi.1,out⟩
  exact fun x hx y hy ↦ (hx.2.2 a).trans (hy.2.2 a).symm

/-- Any later sample avoids all removed rows and columns. Its columns
from a common part still agree on every earlier sampled row. -/
theorem laterStep : LaterStep := by
  intro I J _ _ f m n p q R S P Q _ ref takeQ
  refine ⟨fun a b eq ↦ (ref.1 (takeQ.1 b)).2 ⟨a,eq⟩,?_,?_⟩
  · intro a b eq
    obtain ⟨B,hb,hx⟩ := Set.mem_sUnion.mp (takeQ.2.1 b)
    obtain ⟨_,⟨A,ha,z,rfl,_⟩,sub⟩ := (ref.2 B hb).1
    exact (sub hx).2.1 ⟨a,eq⟩
  intro a b c h
  obtain ⟨B,hb,hx,hy⟩ := takeQ.2.2 b c h
  obtain ⟨_,⟨A,ha,z,rfl,_⟩,sub⟩ := (ref.2 B hb).1
  exact ((sub hx).2.2 a).trans ((sub hy).2.2 a).symm

end GroupOptimization.GeneralDeltaIP.Laminar

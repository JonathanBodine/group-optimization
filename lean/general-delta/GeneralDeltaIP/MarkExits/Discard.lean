import GeneralDeltaIP.MarkExits.Sample
import GeneralDeltaIP.MarkNetwork.Boundary

/-! # Discarding pieces which consume a vertex of the old boundary

A vertex lost from the boundary forces every incident edge outside Y
into the piece. Edge-disjoint pieces thus cannot lose the same vertex.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.ExitSelection

open Finset GraphReduction
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {Y X Z : Set ι} {v : V}

theorem consumed (old : v ∈ border G Y) (lost : v ∉ border G (Y ∪ X))
    {i : ι} (out : i ∉ Y) (inc : Incident G i v) : i ∈ X := by
  by_contra miss
  apply lost
  refine ⟨?_,i,fun h ↦ miss (h.resolve_left out),inc⟩
  rw [touches_union]
  exact .inl old.1

theorem contact (G : Ends ι V) (Y X : Set ι) : exits G Y X ⊆ touches G X := by
  rintro v ⟨⟨touch,i,out,inc⟩,new⟩
  rw [touches_union] at touch
  exact touch.resolve_left fun h ↦ new ⟨h,i,fun y ↦ out (.inl y),inc⟩

theorem shared (away : Disjoint Y Z) (dis : Disjoint X Z)
    (hx : v ∈ touches G X) (hz : v ∈ touches G Z) (off : v ∉ border G Y) :
    v ∈ exits G Y X := by
  obtain ⟨i,hi,inc⟩ := hz
  refine ⟨⟨?_,i,?_,inc⟩,off⟩
  · rw [touches_union]
    exact .inr hx
  rintro (hy|hx)
  · exact Set.disjoint_left.mp away hy hi
  exact Set.disjoint_left.mp dis hx hi

variable [Fintype C] [Fintype V] {e : C → Fin 3 → ι} {s d : ℕ}
    {L : C → Set ι} {F : Finset C}

theorem discard (pool : Pool G e s d Y F L) :
    ∃ T ⊆ F, s * (width G Y + 1) ≤ T.card ∧ ∀ c ∈ T, (exits G Y (L c)).ncard = d := by
  let bad := F.filter fun c ↦ ¬ border G Y ⊆ border G (Y ∪ L c)
  have sub : bad ⊆ F := filter_subset _ _
  have loss (c : ↥bad) : ∃ v : border G Y, v.val ∉ border G (Y ∪ L c.val) := by
    obtain ⟨v,hv,miss⟩ := Set.not_subset.mp (mem_filter.mp c.property).2
    exact ⟨⟨v,hv⟩,miss⟩
  choose f hf using loss
  have inj : Function.Injective f := by
    intro c b eq
    by_contra ne
    obtain ⟨i,out,inc⟩ := (f c).property.2
    have hc := consumed (f c).property (hf c) out inc
    have hb := consumed (f b).property (hf b) out (eq ▸ inc)
    have dis := pool.separate _ (sub c.property) _ (sub b.property) (fun h ↦ ne (Subtype.ext h))
    exact Set.disjoint_left.mp dis hc hb
  have bound : bad.card ≤ width G Y := by
    rw [width,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  refine ⟨F \ bad,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card sub
    have := pool.many
    omega
  intro c hc
  obtain ⟨mem,good⟩ := mem_sdiff.mp hc
  have keep : border G Y ⊆ border G (Y ∪ L c) :=
    by_contra fun lost ↦ good (mem_filter.mpr ⟨mem,lost⟩)
  have eq := Set.ncard_union_add_ncard_inter (border G Y) (exits G Y (L c))
  have union : border G Y ∪ exits G Y (L c) = border G (Y ∪ L c) :=
    Set.union_sdiff_cancel keep
  have inter : border G Y ∩ exits G Y (L c) = ∅ := by ext; simp [exits]
  rw [union,inter,Set.ncard_empty] at eq
  have := (pool.pieces c mem).2.2.2
  unfold width at this
  omega

end GroupOptimization.GeneralDeltaIP.Mark.ExitSelection

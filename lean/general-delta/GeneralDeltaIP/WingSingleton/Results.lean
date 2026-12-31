import GeneralDeltaIP.WingSingleton.Reach

/-! # Three-connectivity forces the first live class to be a singleton

Modulo the supported section, all readings on the reachable region
are multiples of the first class indicator. The complementary shore
has at least two labels since it includes the complement of an
order-two block. This gives the order-one cut in 0cd950cacba72db5.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Module
open scoped Classical

namespace Singleton

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P : Chart B D}

theorem order_le (h : Classes P I J)
    (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J) :
    cutOrder B (region P I J) ≤ 1 := by
  let X := region P I J
  let v := fun e : X ↦ if e.val ∈ I then (1 : ZMod 2) else 0
  let L := Submodule.span (ZMod 2) {v}
  let W := sectionSpace B X ⊔ L
  let r := restrictCoords (ZMod 2) X
  have line {y : ι → ZMod 2} (a : ZMod 2)
      (hy : ∀ e ∈ X, y e = if e ∈ I then a else 0) : r y ∈ W := by
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a,?_⟩)
    funext e
    change a * v e = y e
    rw [hy _ e.property]
    simp [v]
  have le : project B X ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := P.decompose x hx
    obtain ⟨a,_,values⟩ := h.values y hy
    have cy : r y ∈ W := by
      apply line a
      intro e he
      simpa only [ite_eq_right (outside h stop he)] using values e (inside h he)
    change r x ∈ W
    rw [eq,map_add,map_sum]
    apply W.add_mem cy
    refine W.sum_mem fun i hi ↦ ?_
    rw [map_smul]
    apply W.smul_mem
    have mem := Set.mem_toFinset.mp hi
    by_cases src : Source P I J i
    · exact Submodule.mem_sup_left (source_section mem src)
    obtain ⟨b,other⟩ := other_row h stop mem src
    exact line b other
  have dim : finrank (ZMod 2) L ≤ 1 := by
    by_cases zero : v = 0
    · unfold L
      rw [Submodule.span_singleton_eq_bot.mpr zero,finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton zero).le
  have rank := Submodule.finrank_mono le
  unfold W at rank
  have := Submodule.finrank_sup_add_finrank_inf_eq (sectionSpace B X) L
  have := cutOrder_add_finrank_sectionSpace B X
  change cutOrder B X ≤ 1
  omega

end Singleton

theorem singleton_of_noPath (np : NoPath) : Singleton := by
  intro ι _ B D P I J conn two hidden h
  let X := Singleton.region P I J
  have low : cutOrder B X ≤ 1 := Singleton.order_le h (np B D P I J two hidden h)
  have left : Nat.card I ≤ Nat.card X :=
    Nat.card_le_card_of_injective (Set.inclusion (show I ⊆ X from Set.subset_union_left))
      (Set.inclusion_injective _)
  have right : 2 ≤ Nat.card ↥(Xᶜ : Set ι) := by
    rw [Nat.card_eq_fintype_card,← two,← cutOrder_compl B D]
    exact (cutOrder_le_card B Dᶜ).trans (Fintype.card_le_of_injective
      (Set.inclusion (Set.compl_subset_compl.mpr (Singleton.inside h))) (Set.inclusion_injective _))
  have := conn.2 X
  omega

end GroupOptimization.GeneralDeltaIP.Wing

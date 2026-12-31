import GeneralDeltaIP.WingExtend.Between
import GeneralDeltaIP.WingFamily.Results
import GeneralDeltaIP.BlockChoose.Results
import GeneralDeltaIP.BlockClear.Pins

/-! # Extending private slots over groups of surviving wings

First prescribe the old entries by a supported word of the original space.
Then prescribe the residual values on a private basis for the space with
the old entries pinned. Disjointness lets the local choices be united.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Binary Block Function
open scoped Classical

namespace SlotExtension

variable {ι : Type} [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}

theorem extend (sub : I ⊆ D)
    (free : ∀ x : ι → ZMod 2, ∃ z ∈ W, support z ⊆ D ∧ ∀ i ∈ I, z i = x i) :
    ∃ J, J ⊆ D ∧ I ⊆ J ∧ Private W D J := by
  obtain ⟨K,inside,basis⟩ := choose_eq (center W I) D
  refine ⟨I ∪ K,Set.union_subset sub inside,Set.subset_union_left,fun x ↦ ?_⟩
  obtain ⟨z,hz,sz,eq⟩ := free x
  obtain ⟨v,⟨hv,sv,val⟩,unique⟩ := basis (x - z)
  refine ⟨v + z,⟨W.add_mem hv.1 hz,?_,?_⟩,?_⟩
  · intro i ne
    by_contra out
    have vi : v i = 0 := by_contra fun h ↦ out (sv h)
    have zi : z i = 0 := by_contra fun h ↦ out (sz h)
    exact ne (by simp [vi,zi])
  · rintro i ⟨hi,old | fresh⟩
    · have zero : v i = 0 := congrFun (LinearMap.mem_ker.mp hv.2) ⟨i,old⟩
      simp [zero,eq i old]
    simp [val i ⟨hi,fresh⟩]
  rintro w ⟨hw,sw,read⟩
  apply sub_eq_iff_eq_add.mp
  refine unique _ ⟨⟨W.sub_mem hw hz,LinearMap.mem_ker.mpr ?_⟩,?_,?_⟩
  · funext i
    exact sub_eq_zero.mpr ((read _ ⟨sub i.property,.inl i.property⟩).trans
      (eq _ i.property).symm)
  · intro i ne
    by_contra out
    have wi : w i = 0 := by_contra fun h ↦ out (sw h)
    have zi : z i = 0 := by_contra fun h ↦ out (sz h)
    exact ne (by simp [wi,zi])
  rintro i ⟨hi,hk⟩
  simp [read i ⟨hi,.inr hk⟩]

end SlotExtension

theorem extendGroups : ExtendGroups := by
  intro ι C _ _ B p I Y Z F hp pruned
  let W := chop B (region p Y) (region p Z)
  have localSlots (A : ↥F) :
      ∃ K, K ⊆ region p A.val ∧ region p A.val ∩ I ⊆ K ∧ Private W (region p A.val) K := by
    have dis : Disjoint (region p A.val) (region p Y ∪ region p Z) := by
      rw [← region_union]
      exact Set.disjoint_left.mpr fun _ a b ↦ disjoint_left.mp (pruned.separate _ A.property) a b
    apply SlotExtension.extend Set.inter_subset_left
    intro x
    obtain ⟨z,hz,sz,eq⟩ := hp.clear_on (region_whole p A.val) x
    exact ⟨z,supported_chop dis hz sz,sz,eq⟩
  choose K inside old basis using localSlots
  let J := ⋃ A : ↥F, K A
  refine ⟨J,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha⟩ := Set.mem_iUnion.mp hi
    exact mem_biUnion.mpr ⟨A.val,A.property,inside A ha⟩
  · rintro i ⟨hi,hf⟩
    obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hf
    exact Set.mem_iUnion.mpr ⟨⟨A,ha⟩,old _ ⟨ia,hi⟩⟩
  intro A ha x
  have agree : region p A ∩ J = region p A ∩ K ⟨A,ha⟩ := by
    ext i
    constructor
    · rintro ⟨ia,ij⟩
      obtain ⟨T,it⟩ := Set.mem_iUnion.mp ij
      have eq : T = ⟨A,ha⟩ := Subtype.ext (by_contra fun ne ↦
        disjoint_left.mp (pruned.disjoint _ T.property _ ha ne) (inside T it) ia)
      exact ⟨ia,eq ▸ it⟩
    exact fun h ↦ ⟨h.1,Set.mem_iUnion.mpr ⟨_,h.2⟩⟩
  rw [agree]
  exact basis ⟨A,ha⟩ x

end GroupOptimization.GeneralDeltaIP.Wing

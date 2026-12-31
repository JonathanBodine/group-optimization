import GeneralDeltaIP.WingRetain.Markers
import GeneralDeltaIP.WingPorts.Results
import GeneralDeltaIP.WingFamily.Results

/-! # Restoring the wings outside the surviving groups

All retained nonsingletons outside the groups are good. Start at the
original center with the additional pins imposed, copy its markers and
restore the corresponding wings by triangle gluing. This keeps the same
initial distance bound, as required by 98c6ed174daf279d.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block Finset
open scoped Classical

theorem wingRestore : WingRestore := by
  intro ι C _ _ B P p I J Y Z F hc sys prune W slots
  let T := univ.filter fun c ↦ c ∉ Y ∪ Z ∧ c ∉ packed F ∧ 2 ≤ Nat.card (fiber p c)
  have spec (c : ↥T) : c.val ∉ Y ∪ Z ∧ c.val ∉ packed F ∧ 2 ≤ Nat.card (fiber p c.val) :=
    (mem_filter.mp c.property).2
  have large (c : ↥T) := (spec c).2.2
  have aug (c : ↥T) : Augments B (fiber p c.val) :=
    by_contra fun bad ↦ prune.good _ (spec c).1 (spec c).2.1
      ⟨(sys.wings _ (large c)).1.2.1,bad⟩
  choose g good using fun c : ↥T ↦ localize B _ (aug c)
  obtain ⟨r,reps⟩ := copyPorts B p P T I g sys large good
  have apart (c : ↥T) : Disjoint (fiber p c.val) (region p Y ∪ region p Z) := by
    rw [← region_union]
    exact Set.disjoint_left.mpr fun i hi mem ↦
      (spec c).1 ((show p i = c.val from hi) ▸ (show p i ∈ Y ∪ Z from mem))
  have jt : Disjoint J (region p T) :=
    Set.disjoint_left.mpr fun i hj ht ↦ (spec ⟨p i,ht⟩).2.1 (slots.1 hj)
  have yz : Disjoint (region p Y) (region p Z) :=
    Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp prune.apart hy hz
  have yj : Disjoint (region p Y) J := by
    refine Set.disjoint_left.mpr fun i hy hj ↦ ?_
    obtain ⟨A,hA,mem⟩ := mem_biUnion.mp (show p i ∈ F.biUnion id from slots.1 hj)
    exact Finset.disjoint_left.mp (prune.separate A hA) mem (mem_union.mpr (Or.inl hy))
  have cover (i) (hi : i ∈ I) (ny : i ∉ region p Y) (nz : i ∉ region p Z)
      (nj : i ∉ J) : i ∈ region p T := by
    exact mem_filter.mpr ⟨mem_univ _,fun h ↦ (mem_union.mp h).elim ny nz,
      fun h ↦ nj (slots.2.1 ⟨hi,h⟩),Retain.size_of_pin hc sys.pins hi⟩
  let V := center (center B I) (region p Z ∪ J)
  refine ⟨ι,inferInstance,V,?_,center_distance _ _⟩
  have restore := openPorts B W p T I J g sys.pins jt good fun c ↦ between_chop B _ _ _ (apart c)
  have eq : center W (J ∪ (I ∩ region p T)) = keep V (region p Y)ᶜ :=
    Retain.cleared sys.pins (region_whole p Y) yz yj cover
  rw [eq] at restore
  exact (Retain.markers (V := V) (p := p) (g := g) (fun c ↦ (good c).2.1)
    (fun c ↦ (apart c).mono_right Set.subset_union_left) r
    (fun x hx ↦ reps x hx.1)).trans restore

end GroupOptimization.GeneralDeltaIP.Wing

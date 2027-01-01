import GeneralDeltaChallenges.AstraRegularJoint
import GeneralDeltaIP.WingRetain.Pins
import GeneralDeltaIP.WingExtend.Results
import GeneralDeltaIP.BlockGood.Marker
import GeneralDeltaIP.BlockTable.Indicators
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.Replication.Read

/-! # Clearing the joint reading map without changing its image -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Joint

open Binary Function Wing Block Relations
open scoped Classical

variable {ι C A M : Type}

open PairRepair Replication

private theorem representative [Fintype C] {B : Space ι} {p : ι → C} {I : Set ι}
    (hp : Pivots B p I) (c : C) (g : Form ι)
    (h : Untouched B (fiber p c) g)
    (shown : Shows (center B I) (fiber p c) Set.univ) :
    ∃ i, ∀ x ∈ center B I, x i = g x := by
  have read : Wing.Reads (center B I) (fiber p c) g :=
    fun x _ z ↦ (h.locality x 0 z).trans (map_zero _)
  obtain ⟨x,hx,nz⟩ := h.nonzero
  obtain ⟨y,hy,sub,agree⟩ := (hp c x).exists
  have whole : Whole p (fiber p c)ᶜ := fun _ _ eq hi hj ↦ hi (eq.trans hj)
  obtain ⟨z,hz,off,eq⟩ := hp.clear_on whole x
  have mem : x-y-z ∈ center B I := by
    refine mem_center_iff.mpr ⟨B.sub_mem (B.sub_mem hx hy) hz,fun j hj ↦ ?_⟩
    by_cases inD : j ∈ fiber p c
    · have zero : z j = 0 := by_contra fun ne ↦ off ne inD
      simp [zero,agree j ⟨inD,hj⟩]
    have zero : y j = 0 := by_contra fun ne ↦ inD (sub ne)
    simp [zero,eq j ⟨inD,hj⟩]
  have zero : g z = 0 := (h.locality z 0 fun _ h ↦ by_contra fun ne ↦ off ne h).trans (map_zero _)
  obtain ⟨j,_,result⟩ := shown g read ⟨_,mem,by simpa [h.kills y hy sub,zero] using nz⟩
  exact ⟨j,result⟩

private theorem map_center {W : Space ι} {J : Set ι}
    {L : Bits ι →ₗ[ZMod 2] Bits M} (free : onto (W ⊓ LinearMap.ker L) J) :
    W.map L = (center W J).map L := by
  refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := free x
  exact ⟨x-y,mem_center_iff.mpr ⟨W.sub_mem hx hy.1,fun i hi ↦ sub_eq_zero.mpr (eq i hi).symm⟩,
    by rw [map_sub,LinearMap.mem_ker.mp hy.2,sub_zero]⟩

private theorem bit_zero {W : Space ι} {D : Set ι} {x} {f : Form ι}
    (bit : Bit W D f) (hx : x ∈ W) (sub : support x ⊆ D) : f x = 0 :=
  (bit x hx).mpr (mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦
    by_contra fun he ↦ i.property (sub he),rfl⟩)

theorem readings : Readings := by
  intro ι C A M _ _ _ _ B p I Y Z D c f g hp wy wz yz apart clean W bit marks
  let R := (Y ∪ Z)ᶜ
  let L : Bits ι →ₗ[ZMod 2] Bits (A ⊕ M) := LinearMap.pi (Sum.elim f g)
  have slots (a) : ∃ K, K ⊆ D a ∧ D a ∩ I ⊆ K ∧ Private W (D a) K := by
    apply SlotExtension.extend Set.inter_subset_left
    intro x
    obtain ⟨z,hz,sz,eq⟩ := hp.clear_on (clean a).1 x
    exact ⟨z,supported_chop (clean a).2 hz sz,sz,eq⟩
  choose K inside old basis using slots
  let J := ⋃ a, K a
  let N := J ∪ (I ∩ R)
  have free : onto (W ⊓ LinearMap.ker L) N := by
    apply (onUnits _ _).mpr
    intro i hi
    let x : Bits ι := fun j ↦ if j = i then 1 else 0
    by_cases h : ∃ a, i ∈ D a
    · obtain ⟨a,ha⟩ := h
      obtain ⟨z,hz,sz,eq⟩ := (basis a x).exists
      have off (j) (out : j ∉ D a) : z j = 0 := by_contra fun n ↦ out (sz n)
      refine ⟨z,⟨hz,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · funext t
        cases t with
        | inl b =>
          change f b z = 0
          by_cases same : b = a
          · subst b
            exact bit_zero (bit a).2 hz sz
          exact (bit b).2.of_local_zero hz fun j hj ↦ off j (Set.disjoint_left.mp (apart same) hj)
        | inr m =>
          change g m z = 0
          exact ((marks m).2.2.2.locality z 0 fun j hj ↦
            off j (Set.disjoint_left.mp ((marks m).2.1 a) hj)).trans (map_zero _)
      intro j hj
      by_cases inD : j ∈ D a
      · apply eq j
        refine ⟨inD,?_⟩
        rcases hj with hj|hj
        · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hj
          have same : b = a := by_contra fun ne ↦
            Set.disjoint_left.mp (apart ne) (inside b hb) inD
          exact same ▸ hb
        exact old a ⟨inD,hj.1⟩
      exact (off j inD).trans (ite_eq_right (show j ≠ i from fun e ↦ inD (e ▸ ha))).symm
    have out (a) : i ∉ D a := fun z ↦ h ⟨a,z⟩
    have avoid : i ∈ R := (hi.resolve_left fun hj ↦ by
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hj
      exact out a (inside a ha)).2
    have dis : Disjoint (fiber p (p i)) (Y ∪ Z) := by
      refine Set.disjoint_left.mpr ?_
      rintro j hj (hy|hz)
      · exact avoid (.inl (wy hj hy))
      exact avoid (.inr (wz hj hz))
    obtain ⟨z,hz,sz,eq⟩ := (hp (p i) x).exists
    have mem : z ∈ W := supported_chop dis hz sz
    have zero (j) (hj : p j ≠ p i) : z j = 0 := by_contra fun ne ↦ hj (sz ne)
    have other (j a) (hj : j ∈ D a) : p j ≠ p i := fun e ↦ out a ((clean a).1 e hj)
    refine ⟨z,⟨mem,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · funext t
      cases t with
      | inl a =>
        exact (bit a).2.of_local_zero mem fun j hj ↦ zero j (other j a hj)
      | inr m =>
        change g m z = 0
        by_cases same : c m = p i
        · exact (marks m).2.2.2.kills z hz (same.symm ▸ sz)
        exact ((marks m).2.2.2.locality z 0 fun j hj ↦
          zero j (fun e ↦ same ((show p j = c m from hj).symm.trans e))).trans (map_zero _)
    intro j hj
    by_cases hji : p j = p i
    · apply eq j
      refine ⟨hji,(hj.resolve_left ?_).1⟩
      intro hj
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hj
      exact other j a (inside a ha) hji
    exact (zero j hji).trans (ite_eq_right (show j ≠ i from fun e ↦ hji (congrArg p e))).symm
  let V := center (center B I) (Z ∪ J)
  have yj : Disjoint Y J := by
    refine Set.disjoint_left.mpr fun i hy hj ↦ ?_
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (clean a).2 (inside a ha) (.inl hy)
  have eq : center W N = keep V Yᶜ :=
    Retain.cleared hp wy yz yj (fun _ _ hy hz _ h ↦ h.elim hy hz)
  choose r hr read using fun a ↦ GoodExpansion.marker (basis a) (bit a).1 (bit a).2
  choose t ht using fun m ↦ representative hp _ _ (marks m).2.2.2 (marks m).2.2.1
  let u := Sum.elim r t
  have eval (x) (hx : x ∈ V) : L (Yᶜ.indicator x) = Replication.read (ZMod 2) u x := by
    funext i
    cases i with
    | inl a =>
      have live : r a ∈ Yᶜ := fun h ↦ Set.disjoint_left.mp (clean a).2 (hr a) (.inl h)
      have mem : Yᶜ.indicator x ∈ center W N := eq.symm ▸ mem_keep_iff.mpr ⟨x,hx,rfl⟩
      exact (read a _ mem.1 (fun j hj ↦ (mem_center_iff.mp mem).2 _
        (.inl (Set.mem_iUnion.mpr ⟨a,hj.2⟩)))).trans (Set.indicator_of_mem live x)
    | inr m =>
      exact ((marks m).2.2.2.locality _ x fun i hi ↦ Set.indicator_of_mem
        (show i ∈ Yᶜ from fun h ↦ Set.disjoint_left.mp (marks m).1 hi (.inl h)) x).trans
        (ht m _ hx.1).symm
  have same : W.map L = copies V u := by
    rw [map_center free,eq]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := mem_keep_iff.mp hy
      exact mem_copies.mpr ⟨z,hz,(eval z hz).symm⟩
    intro h
    obtain ⟨z,hz,rfl⟩ := mem_copies.mp h
    exact ⟨_,mem_keep_iff.mpr ⟨z,hz,rfl⟩,eval z hz⟩
  change regularDistance (W.map L) ≤ _
  rw [same]
  exact (regularDistance_copies_le u V).trans (center_distance _ _)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Joint

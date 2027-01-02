import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair
import GroupOptimization.DeltaModularIP.Shared.Wing.Groups

/-! # Pinned and projected words on the original labels

Both operations retain zero labels. In particular the pinned space is
the section padded with a zero summand, which cannot increase distance
to regularity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Block Binary
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {Z D : Set ι}
    {x : ι → ZMod 2}

theorem mem_center_iff :
    x ∈ center U Z ↔ x ∈ U ∧ ∀ i ∈ Z, x i = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h i i.property⟩

theorem mem_keep_iff :
    x ∈ keep U D ↔ ∃ z ∈ U, D.indicator z = x := by
  rw [keep,mem_cutSum,Submodule.mem_bot,mem_project]
  constructor
  · rintro ⟨⟨z,hz,eq⟩,zero⟩
    refine ⟨z,hz,?_⟩
    funext i
    by_cases hi : i ∈ D
    · exact (Set.indicator_of_mem hi z).trans (congrFun eq ⟨i,hi⟩)
    exact (Set.indicator_of_notMem hi z).trans (congrFun zero ⟨i,hi⟩).symm
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz,funext fun i ↦ (Set.indicator_of_mem i.property z).symm⟩,
    funext fun i ↦ Set.indicator_of_notMem i.property z⟩

namespace Cost

theorem center_eq (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    center U Sᶜ = cutSum S (sectionSpace U S) ⊥ := by
  ext y
  rw [center,Submodule.mem_inf,LinearMap.mem_ker,mem_cutSum,Submodule.mem_bot]
  constructor
  · exact fun h ↦ ⟨mem_sectionSpace.mpr ⟨y,h.1,h.2,rfl⟩,h.2⟩
  rintro ⟨hs,hc⟩
  obtain ⟨z,hz,zero,eq⟩ := mem_sectionSpace.mp hs
  have same : z = y := by
    funext i
    by_cases hi : i ∈ S
    · exact congrFun eq ⟨i,hi⟩
    exact congrFun (zero.trans hc.symm) ⟨i,hi⟩
  exact ⟨same ▸ hz,hc⟩

theorem center_regular {S : Set ι} (h : Regular (sectionSpace U S)) :
    Regular (center U Sᶜ) := by
  rw [center_eq]
  exact h.cutSum regular_bot

theorem keep_project (U : Submodule (ZMod 2) (ι → ZMod 2)) {S D : Set ι} (sub : D ⊆ S) :
    project (keep U S) D = project U D := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_keep_iff.mp hx
    exact mem_project.mpr ⟨z,hz,funext fun i ↦ (Set.indicator_of_mem (sub i.property) z).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact mem_project.mpr ⟨_,mem_keep_iff.mpr ⟨x,hx,rfl⟩,
    funext fun i ↦ Set.indicator_of_mem (sub i.property) x⟩

end Cost

theorem center_distance [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (Z : Set ι) :
    regularDistance (center U Z) ≤ regularDistance U := by
  have h := regularDistance_cutSum_le Zᶜ (sectionSpace U Zᶜ) ⊥
  rw [← Cost.center_eq,compl_compl,regular_bot.zero,add_zero] at h
  exact h.trans (regularDistance_sectionSpace_le U Zᶜ)

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Moving disjoint pins past deletion

Pinning a retained coordinate commutes with deletion. For a section
after deletion, the discarded coordinates may carry arbitrary values
in the original word, so the corresponding original section includes
the discarded shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Cost

open Block Binary
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) {D S Y Z : Set ι}

theorem commute (sub : Z ⊆ S) :
    keep (center U Z) S = center (keep U S) Z := by
  ext x
  rw [mem_keep_iff,mem_center_iff,mem_keep_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hu,zero⟩ := mem_center_iff.mp hz
    exact ⟨⟨z,hu,rfl⟩,fun i hi ↦ (Set.indicator_of_mem (sub hi) z).trans (zero i hi)⟩
  rintro ⟨⟨z,hz,rfl⟩,zero⟩
  exact ⟨z,mem_center_iff.mpr ⟨hz,fun i hi ↦
    (Set.indicator_of_mem (sub hi) z).symm.trans (zero i hi)⟩,rfl⟩

theorem section_center (dis : Disjoint D Z) :
    sectionSpace (center U Z) D = sectionSpace U D := by
  refine le_antisymm (sectionSpace_mono inf_le_left _) ?_
  intro y hy
  obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
  refine mem_sectionSpace.mpr ⟨z,mem_center_iff.mpr ⟨hz,?_⟩,zero,rfl⟩
  exact fun i hi ↦ congrFun zero ⟨i,fun hd ↦ Set.disjoint_left.mp dis hd hi⟩

theorem section_keep (dis : Disjoint D Y) :
    sectionSpace (keep U Yᶜ) D = project (center U (D ∪ Y)ᶜ) D := by
  have sub (i) (hi : i ∈ D) : i ∈ Yᶜ := Set.disjoint_left.mp dis hi
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_keep_iff.mp hz
    refine mem_project.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
    · intro i hi
      have hit : i ∈ Yᶜ := fun mem ↦ hi (Or.inr mem)
      exact (Set.indicator_of_mem hit x).symm.trans
        (congrFun zero ⟨i,fun mem ↦ hi (Or.inl mem)⟩)
    exact funext fun i ↦ (Set.indicator_of_mem (sub _ i.property) x).symm
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hu,zero⟩ := mem_center_iff.mp hx
  refine mem_sectionSpace.mpr ⟨_,mem_keep_iff.mpr ⟨x,hu,rfl⟩,?_,
    funext fun i ↦ Set.indicator_of_mem (sub _ i.property) x⟩
  funext i
  by_cases hit : i.val ∈ Yᶜ
  · refine (Set.indicator_of_mem hit x).trans (zero i ?_)
    exact fun h ↦ h.elim i.property hit
  exact Set.indicator_of_notMem hit x

theorem section_regular [Fintype ι] (dis : Disjoint D Y) (h : Regular (sectionSpace U (D ∪ Y))) :
    Regular (sectionSpace (keep U Yᶜ) D) := by
  rw [section_keep U dis]
  exact (center_regular h).project D

theorem order_keep [Fintype ι] (dis : Disjoint D Y) :
    cutOrder (keep U Yᶜ) D ≤ cutOrder U D := by
  have sub : D ⊆ Yᶜ := fun _ hi ↦ Set.disjoint_left.mp dis hi
  have inc : sectionSpace U D ≤ sectionSpace (keep U Yᶜ) D := by
    rw [section_keep U dis]
    intro y hy
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    exact mem_project.mpr ⟨x,mem_center_iff.mpr ⟨hx,fun i hi ↦
      congrFun zero ⟨i,fun hd ↦ hi (Or.inl hd)⟩⟩,rfl⟩
  have h := cutOrder_add_finrank_sectionSpace (keep U Yᶜ) D
  rw [keep_project U sub] at h
  have := Submodule.finrank_mono inc
  have := cutOrder_add_finrank_sectionSpace U D
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Restoring one block by a triangle gluing

The augmented projection supplies the labels of the block. All other
labels and every public marker are read from the previous packet.
Locality keeps the unused markers unchanged throughout the splice.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.OpenPorts

open Binary Block Replication
open scoped Classical

variable {ι C : Type} {B W : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι} {g : C → Ports ι} {c : C}

private theorem parity (bw : Between B W D) (good : GoodPorts B D (g c)) (K : Set ι)
    (z : ι ⊕ C × Fin 3 → ZMod 2) (hz : z ∈ packet (center W K) g) :
    z (.inr (c,2)) = z (.inr (c,0)) + z (.inr (c,1)) := by
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨a,ha,agree⟩ := lift bw hx.1
  change g c 2 x = g c 0 x + g c 1 x
  have eq := good.2.1 a x agree
  rw [← eq 2,← eq 0,← eq 1]
  exact (good.1.triangle.2 _ _ _).mp ⟨mark D (g c) a,⟨a,ha,rfl⟩,rfl,rfl,rfl⟩

private theorem preserve (others : ∀ d, d ≠ c → Local Dᶜ (g d))
    {x y : ι → ZMod 2} (out : ∀ i ∉ D, x i = y i) (eq : ∀ j, g c j x = g c j y)
    (d : C) (j : Fin 3) : g d j x = g d j y := by
  by_cases same : d = c
  · exact same.symm ▸ eq j
  exact others d same x y out j

theorem step [Fintype ι] [Fintype C] {η : Type} {A : Submodule (ZMod 2) (η → ZMod 2)}
    (hp : Private B D I) (bw : Between B W D) (good : GoodPorts B D (g c))
    (others : ∀ d, d ≠ c → Local Dᶜ (g d)) (dis : Disjoint D K)
    (prev : Expansion A (packet (center W (K ∪ (D ∩ I))) g)) :
    Expansion A (packet (center W K) g) := by
  let select : ι ⊕ C × Fin 3 → (D ⊕ Fin 3) ⊕ (ι ⊕ C × Fin 3) :=
    Sum.elim (fun i ↦ if hi : i ∈ D then .inl (.inl ⟨i,hi⟩) else .inr (.inl i))
      (fun pair ↦ .inr (.inr pair))
  let b := fun j : Fin 3 ↦ (Sum.inr (c,j) : ι ⊕ C × Fin 3)
  suffices eq : packet (center W K) g = copies
      (matching (B.map (mark D (g c))) (packet (center W (K ∪ (D ∩ I))) g) Sum.inr b)
      select by
    rw [eq]
    exact (prev.triangle good.2.2 good.1.triangle (b := b) (parity bw good _)).read select
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,agree⟩ := lift bw hx.1
    obtain ⟨y,hy,out,same⟩ := prepare hp bw good dis hx
    have matched (j) : g c j a = g c j y := (good.2.1 a x agree j).trans (same j).symm
    refine mem_copies.mpr ⟨Sum.elim (mark D (g c) a) (packetMap g y),
      mem_matching_elim.mpr ⟨⟨a,ha,rfl⟩,⟨y,hy,rfl⟩,matched⟩,?_⟩
    funext l
    rcases l with i | ⟨d,j⟩
    · by_cases hi : i ∈ D
      · simpa [select,hi,mark,packetMap] using agree i hi
      simpa [select,hi,packetMap] using out i hi
    exact preserve others out same d j
  intro hz
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hz
  obtain ⟨both,matched⟩ := mem_matching.mp hv
  obtain ⟨⟨a,ha,left⟩,⟨y,hy,right⟩⟩ := mem_directSum.mp both
  have same (j) : g c j a = g c j y :=
    (congrFun left (.inr j)).trans ((matched j).trans (congrFun right (.inr (c,j))).symm)
  let x := fun i : ι ↦ v (select (.inl i))
  have inside (i) (hi : i ∈ D) : x i = a i := by
    simpa [x,select,hi,mark] using (congrFun left (.inl ⟨i,hi⟩)).symm
  have outside (i) (hi : i ∉ D) : x i = y i := by
    simpa [x,select,hi,packetMap] using (congrFun right (.inl i)).symm
  have hx := GoodExpansion.splice dis hy (difference bw good ha hy.1 same) inside outside
  refine ⟨x,hx,?_⟩
  funext l
  rcases l with i | ⟨d,j⟩
  · rfl
  have marker (k) : g c k x = g c k y := (good.2.1 x a inside k).trans (same k)
  exact (preserve others outside marker d j).trans (congrFun right (.inr (d,j)))

end GroupOptimization.DeltaModularIP.Shared.Wing.OpenPorts

/-! # Restoring a family of good triangle blocks

Keep all marker triples throughout the induction, even those already
used for gluing. The final coordinate reading discards every marker.
This is the good-block restoration step.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Replication
open scoped Classical

namespace OpenPorts

variable {ι C : Type} [Fintype ι]
    {B W : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {T : Finset C}
    {I J : Set ι} {g : ↥T → Ports ι}

theorem release (hp : Pivots B p I) (dis : Disjoint J (region p T))
    (good : ∀ c : ↥T, GoodPorts B (fiber p c.val) (g c))
    (bw : ∀ c : ↥T, Between B W (fiber p c.val)) (L : Finset C) (sub : L ⊆ T) :
    Expansion (packet (center W (J ∪ (I ∩ region p L))) g) (packet (center W J) g) := by
  induction L using Finset.induction_on with
  | empty =>
    have eq : J ∪ (I ∩ region p ∅) = J := by ext; simp [region]
    rw [eq]
    exact .refl
  | @insert c L fresh ih =>
    let a : ↥T := ⟨c,sub (Finset.mem_insert_self ..)⟩
    have others (d : ↥T) (ne : d ≠ a) : Local (fiber p c)ᶜ (g d) := by
      intro x y agree
      refine (good d).2.1 x y fun i hi ↦ agree i ?_
      exact fun hc ↦ ne (Subtype.ext ((show p i = d.val from hi).symm.trans hc))
    have separate : Disjoint (fiber p c) (J ∪ (I ∩ region p L)) := by
      refine Set.disjoint_left.mpr ?_
      rintro i (eq : p i = c) (hj | ⟨_,hl⟩)
      · exact Set.disjoint_left.mp dis hj (show p i ∈ T from eq.symm ▸ a.property)
      exact fresh (eq ▸ (show p i ∈ L from hl))
    have eq : J ∪ (I ∩ region p (insert c L)) =
        J ∪ (I ∩ region p L) ∪ (fiber p c ∩ I) := by
      ext i
      simp only [region,fiber,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,
        Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq]
    exact (step (hp c) (bw a) (good a) others separate .refl).trans
      (ih (Finset.Subset.trans (Finset.subset_insert c L) sub))

end OpenPorts

theorem openPorts :
    open Finset Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B W : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C) (I J : Set ι) (g : ↥T → Ports ι),
      Pivots B p I → Disjoint J (region p T) →
      (∀ c : ↥T, GoodPorts B (fiber p c.val) (g c)) →
      (∀ c : ↥T, Between B W (fiber p c.val)) →
      Expansion (packet (center W (J ∪ (I ∩ region p T))) g) (center W J) := by
  intro ι C _ _ B W p T I J g hp dis good bw
  have h := OpenPorts.release hp dis good bw T le_rfl
  have eq : copies (packet (center W J) g) Sum.inl = center W J := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy
    intro hx
    exact mem_copies.mpr ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact eq ▸ h.read Sum.inl

end GroupOptimization.DeltaModularIP.Shared.Wing

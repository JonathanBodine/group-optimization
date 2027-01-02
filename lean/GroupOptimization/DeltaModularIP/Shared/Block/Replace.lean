import GroupOptimization.DeltaModularIP.Shared.Block.Good
import GroupOptimization.DeltaModularIP.Shared.Flag.Tangle
import GroupOptimization.DeltaModularIP.Shared.RankError.Reindex

/-! # Private coordinates in each block

Apply an identity chart to the space of words supported on the block.
Every pivot coordinate lies in that block, since a supported word can
read one there. The union of the choices thus works simultaneously.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Function Module Binary Replication RankError
open scoped Classical

variable {ι : Type} [Fintype ι]

private theorem coordinates (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ I : Set ι, ∀ x : ι → ZMod 2, ∃! z, z ∈ U ∧ ∀ i ∈ I, z i = x i := by
  obtain ⟨r,s,e,M,he⟩ := reindex U
  let j : Fin r → ι := e ∘ Sum.inl
  refine ⟨Set.range j,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := (graph_bijective M).2 (x ∘ j)
  have mem : y.val ∈ copies U e := he.symm ▸ y.property
  obtain ⟨z,hz,eq⟩ := mem_copies.mp mem
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (congrFun eq (.inl i)).trans (congrFun hy i)
  rintro w ⟨hw,hwj⟩
  have hw' : read (ZMod 2) e w ∈ RankError.graph M := by
    rw [← he]
    exact mem_copies.mpr ⟨w,hw,rfl⟩
  have same : (⟨_,hw'⟩ : RankError.graph M) = y := by
    apply (graph_bijective M).1
    exact funext fun i ↦ (hwj _ ⟨i,rfl⟩).trans (congrFun hy i).symm
  exact read_injective e.surjective ((congrArg Subtype.val same).trans eq.symm)

theorem choose_eq :
    open Finset Matrix in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
      ∃ I, I ⊆ D ∧ Private B D I := by
  intro ι _ U D
  obtain ⟨I,h⟩ := coordinates (Pair.onSet U D)
  have sub : I ⊆ D := by
    obtain ⟨z,hz,readOne⟩ := (h (fun _ ↦ 1)).exists
    exact fun i hi ↦ (Pair.mem_onSet.mp hz).2 (show z i ≠ 0 from (readOne i hi).symm ▸ one_ne_zero)
  refine ⟨I,sub,fun x ↦ ?_⟩
  simpa only [Pair.mem_onSet,Set.inter_eq_self_of_subset_right sub,and_assoc] using h x

theorem Private.card {U : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    (h : Private U D I) :
    Nat.card ↥(D ∩ I) = finrank (ZMod 2) (sectionSpace U D) := by
  let P := Pair.onSet U D
  let f := (restrictCoords (ZMod 2) (D ∩ I)).comp P.subtype
  have bij : Bijective f := by
    constructor
    · intro x y eq
      obtain ⟨hx,sx⟩ := Pair.mem_onSet.mp x.property
      obtain ⟨hy,sy⟩ := Pair.mem_onSet.mp y.property
      exact Subtype.ext ((h y.val).unique ⟨hx,sx,fun i hi ↦ congrFun eq ⟨i,hi⟩⟩
        ⟨hy,sy,fun _ _ ↦ rfl⟩)
    intro y
    obtain ⟨x,_,eq⟩ := exists_zero_extension (D ∩ I) y
    obtain ⟨z,hz,sz,readZ⟩ := (h x).exists
    refine ⟨⟨z,Pair.mem_onSet.mpr ⟨hz,sz⟩⟩,?_⟩
    exact funext fun i ↦ (readZ _ i.property).trans (congrFun eq i)
  rw [finrank_sectionSpace_eq_finrank_inf_ker]
  change Nat.card ↥(D ∩ I) = finrank (ZMod 2) P
  rw [(LinearEquiv.ofBijective f bij).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

theorem pivots_exists {C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) :
    ∃ I, Pivots U p I := by
  choose J sub ok using fun c ↦ choose_eq U (fiber p c)
  refine ⟨⋃ c, J c,fun c x ↦ ?_⟩
  have eq : fiber p c ∩ (⋃ d, J d) = fiber p c ∩ J c := by
    ext i
    constructor
    · rintro ⟨hi,hu⟩
      obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hu
      have same : d = c := (show p i = d from sub d hd).symm.trans hi
      exact ⟨hi,same ▸ hd⟩
    exact fun hi ↦ ⟨hi.1,Set.mem_iUnion.mpr ⟨c,hi.2⟩⟩
  rw [eq]
  exact ok c x

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Merging a whole shore and replacing its private basis

Use a tag already present on the shore. Every other block either stays
intact or becomes empty. The new private basis may be prescribed on the
merged shore, and the projection of the center outside it is unchanged.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Block

open Module Binary
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {P : Set ι → Prop}
  {h : ℕ} {p : ι → C} {I X K : Set ι} {i : ι}

def mergeTag (p : ι → C) (X : Set ι) (i j : ι) := if j ∈ X then p i else p j

def mergePins (I X K : Set ι) := (X ∩ K) ∪ (I \ X)

theorem mergeTag_fiber (hs : Whole p X) (hi : i ∈ X) :
    fiber (mergeTag p X i) (p i) = X := by
  ext j
  change (if j ∈ X then p i else p j) = p i ↔ j ∈ X
  by_cases hj : j ∈ X
  · simp [hj]
  exact ⟨fun eq ↦ hs (Eq.symm (by simpa [hj] using eq)) hi,fun h ↦ (hj h).elim⟩

theorem mergeTag_other (hs : Whole p X) {c : C} (ne : c ≠ p i) :
    fiber (mergeTag p X i) c = ∅ ∨
      fiber (mergeTag p X i) c = fiber p c ∧ fiber p c ⊆ Xᶜ := by
  have mem (j) : j ∈ fiber (mergeTag p X i) c ↔ j ∉ X ∧ p j = c := by
    change (if j ∈ X then p i else p j) = c ↔ _
    by_cases hj : j ∈ X <;> simp [hj,ne.symm]
  by_cases sub : fiber p c ⊆ Xᶜ
  · right
    exact ⟨Set.ext fun j ↦ (mem j).trans ⟨And.right,fun hj ↦ ⟨sub hj,hj⟩⟩,sub⟩
  left
  apply Set.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨out,eq⟩ := (mem j).mp hj
  exact sub fun k hk inside ↦ out (hs ((show p k = c from hk).trans eq.symm) inside)

theorem mergePins_inside : X ∩ mergePins I X K = X ∩ K := by
  unfold mergePins
  grind

theorem mergePins_outside {D : Set ι} (sub : D ⊆ Xᶜ) :
    D ∩ mergePins I X K = D ∩ I := by
  ext j
  by_cases hj : j ∈ D
  · simp [mergePins,hj,show j ∉ X from sub hj]
  simp [hj]

theorem merge_pivots (hp : Pivots U p I) (hs : Whole p X) (hi : i ∈ X)
    (hk : Private U X K) : Pivots U (mergeTag p X i) (mergePins I X K) := by
  intro c
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    intro x
    rw [mergePins_inside]
    exact hk x
  rcases mergeTag_other hs ne with empty | ⟨same,sub⟩
  · rw [empty]
    intro x
    refine ⟨0,⟨U.zero_mem,by simp,by simp⟩,?_⟩
    exact fun y hy ↦ funext fun j ↦ by_contra fun hn ↦ hy.2.1 (show j ∈ Function.support y from hn)
  rw [same]
  intro x
  rw [mergePins_outside sub]
  exact hp c x

theorem merge_partition [Fintype ι] (hb : Partition U P h p) (hs : Whole p X)
    (hi : i ∈ X) (hc : cutOrder U X ≤ h) (hx : P X) (h0 : P ∅) :
    Partition U P h (mergeTag p X i) := by
  intro c
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    exact ⟨hc,hx⟩
  rcases mergeTag_other hs ne with empty | ⟨same,_⟩
  · rw [empty]
    exact ⟨by simp,h0⟩
  rw [same]
  exact hb c

/-- Replacing the private basis leaves every linear relation among the
external coordinates intact. -/
theorem merge_project [Fintype C] (hp : Pivots U p I) (hs : Whole p X)
    (hi : i ∈ X) (hk : Private U X K) :
    project (center U (mergePins I X K)) Xᶜ = project (center U I) Xᶜ := by
  have whole : Whole (mergeTag p X i) X := by
    have all : Whole (mergeTag p X i) (fiber (mergeTag p X i) (p i)) :=
      fun _ _ eq hj ↦ eq.symm.trans hj
    rwa [mergeTag_fiber hs hi] at all
  have compl {q : ι → C} (s : Whole q X) : Whole q Xᶜ :=
    fun _ _ eq hj ht ↦ hj (s eq.symm ht)
  rw [(merge_pivots hp hs hi hk).project_center (compl whole),hp.project_center (compl hs)]
  have eq : Xᶜ ∩ mergePins I X K = Xᶜ ∩ I := mergePins_outside le_rfl
  congr 1
  ext x
  simp only [LinearMap.mem_ker,funext_iff,Pivots.slots,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.zero_apply]
  constructor
  · intro a j
    exact a ⟨j.val,eq.symm ▸ j.property⟩
  intro a j
  exact a ⟨j.val,eq ▸ j.property⟩

theorem merge_gain [Fintype ι] (hg : PrivateGain U I X) (hk : Private U X K) :
    Nat.card I < Nat.card (mergePins I X K) := by
  have outside : mergePins I X K \ X = I \ X := by
    unfold mergePins
    grind
  have before := Set.ncard_inter_add_ncard_sdiff_eq_ncard I X
  have after := Set.ncard_inter_add_ncard_sdiff_eq_ncard (mergePins I X K) X
  rw [Set.inter_comm] at before
  rw [Set.inter_comm,mergePins_inside,outside] at after
  unfold PrivateGain at hg
  rw [← hk.card] at hg
  simp only [Nat.card_coe_set_eq] at hg ⊢
  omega

theorem merge_one {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {P : Set ι → Prop} {h : ℕ} {p : ι → ι} {I X : Set ι}
    (hp : Pivots U p I) (hb : Partition U P h p) (hs : Whole p X)
    (hg : PrivateGain U I X) (hc : cutOrder U X ≤ h) (hx : P X) (h0 : P ∅) :
    ∃ (q : ι → ι) (J : Set ι), Partition U P h q ∧ Pivots U q J ∧ Nat.card I < Nat.card J := by
  obtain ⟨K,_,hk⟩ := choose_eq U X
  have pos : 0 < Nat.card ↥(X ∩ K) := hk.card.symm ▸ Nat.zero_lt_of_lt hg
  rw [Nat.card_coe_set_eq] at pos
  obtain ⟨i,hi,_⟩ := (Set.ncard_pos (X ∩ K).toFinite).mp pos
  exact ⟨mergeTag p X i,mergePins I X K,merge_partition hb hs hi hc hx h0,
    merge_pivots hp hs hi hk,merge_gain hg hk⟩

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Removing all the bits that vanish on local words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}

theorem Bit.indicator {g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)}
    (h : Bit U D g) {x : ι → ZMod 2} (hx : x ∈ U) (hz : g x = 0) :
    D.indicator x ∈ U := by
  obtain ⟨y,hy,ho,he⟩ := mem_sectionSpace.mp ((h x hx).mp hz)
  have : D.indicator x = y := by
    funext i
    by_cases hi : i ∈ D
    · rw [Set.indicator_of_mem hi]
      exact (congrFun he ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun ho ⟨i,hi⟩).symm
  exact this.symm ▸ hy

theorem Bit.of_local_zero {g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)}
    (h : Bit U D g) {x : ι → ZMod 2} (hx : x ∈ U) (hz : ∀ i ∈ D, x i = 0) :
    g x = 0 :=
  (h x hx).mpr (by rw [show restrictCoords (ZMod 2) D x = 0 from
    funext fun i ↦ hz i i.property]; exact Submodule.zero_mem _)

namespace Table

theorem on_union {x : ι → ZMod 2}
    (h : ∀ c : ↥T, (fiber p c.val).indicator x ∈ U) :
    (region p T).indicator x ∈ U := by
  have he : (region p T).indicator x = ∑ c : ↥T, (fiber p c.val).indicator x := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : p i ∈ T
    · rw [Set.indicator_of_mem (show i ∈ region p T from hi),sum_eq_single ⟨p i,hi⟩]
      · exact (Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl) x).symm
      · exact fun c _ hn ↦ Set.indicator_of_notMem (fun he ↦ hn (Subtype.ext (Eq.symm he))) x
      exact fun hn ↦ (hn (mem_univ _)).elim
    rw [Set.indicator_of_notMem (show i ∉ region p T from hi)]
    refine (sum_eq_zero fun c _ ↦ Set.indicator_of_notMem ?_ x).symm
    exact fun he ↦ hi ((show p i = c.val from he).symm ▸ c.property)
  rw [he]
  exact U.sum_mem fun c _ ↦ h c

theorem external_zero
    (hi : I ⊆ (region p T)ᶜ) (hp : Private U (region p T)ᶜ I)
    (h : ∀ c : ↥T, Bit U (fiber p c.val) (f c)) {x : ι → ZMod 2}
    (hx : x ∈ center U I) (hz : readBits f x = 0) :
    restrictCoords (ZMod 2) (outside p T I) x = 0 := by
  have hy : (region p T).indicator x ∈ U :=
    on_union fun c ↦ (h c).indicator hx.1 (congrFun hz c)
  have he : x - (region p T).indicator x = 0 := by
    refine (hp 0).unique ⟨U.sub_mem hx.1 hy,?_,?_⟩
      ⟨U.zero_mem,by simp,fun _ _ ↦ rfl⟩
    · intro i hn hi'
      exact hn (sub_eq_zero.mpr (Set.indicator_of_mem hi' x).symm)
    intro i his
    have hxi : x i = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,his.2⟩
    simp [Set.indicator_of_notMem (hi his.2),hxi]
  exact funext fun i ↦ (congrFun (sub_eq_zero.mp he) i).trans
    (Set.indicator_of_notMem i.property.1 x)

theorem restore
    (h : ∀ c : ↥T, Bit U (fiber p c.val) (f c))
    (hi : I ⊆ (region p T)ᶜ) (c : ↥T)
    {x z : ι → ZMod 2} (hx : x ∈ U) (hz : z ∈ center U I)
    (hb : ∀ d : ↥T, f d z = if d = c then f d x else 0) :
    ∃ y ∈ center U I, ∀ i ∈ region p T, y i = if p i = c.val then x i else 0 := by
  let t := (fiber p c.val).indicator x
  have hsub : (region p T).indicator (z - t) ∈ U := by
    apply on_union
    intro d
    by_cases he : d = c
    · subst d
      have h' := (h c).indicator (U.sub_mem hz.1 hx)
        (by rw [map_sub,hb,ite_eq_left rfl,sub_self])
      have eq : (fiber p c.val).indicator (z - t) =
          (fiber p c.val).indicator (z - x) :=
        Set.indicator_congr fun i hi ↦ by simp [t,hi]
      rwa [eq]
    have h' := (h d).indicator hz.1 (by rw [hb,ite_eq_right he])
    have eq : (fiber p d.val).indicator (z - t) = (fiber p d.val).indicator z := by
      apply Set.indicator_congr
      intro i hi
      have hn : i ∉ fiber p c.val := fun h' ↦ he (Subtype.ext ((Eq.symm hi).trans h'))
      simp [t,hn]
    rwa [eq]
  refine ⟨z - (region p T).indicator (z - t),⟨U.sub_mem hz.1 hsub,?_⟩,?_⟩
  · refine LinearMap.mem_ker.mpr (funext fun i ↦ ?_)
    have he : z i = 0 := congrFun (LinearMap.mem_ker.mp hz.2) i
    simp [Set.indicator_of_notMem (hi i.property),he]
  intro i hmem
  rw [Pi.sub_apply,Set.indicator_of_mem hmem,Pi.sub_apply,sub_sub_cancel]
  simp [t,Set.indicator,fiber]

end Table

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # A free family has an injective exterior reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Table

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}

variable [Fintype ι]

/-- Removing the private coordinates on the exterior leaves precisely
the cut order in independent exterior readings. -/
theorem outside_rank (hi : I ⊆ (region p T)ᶜ) (hp : Private U (region p T)ᶜ I) :
    finrank (ZMod 2) (project (center U I) (outside p T I)) = cutOrder U (region p T) := by
  have hs : center U I ⊓ LinearMap.ker (restrictCoords (ZMod 2) (outside p T I)) =
      U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (region p T)ᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨hx,h₁⟩,h₂⟩
      refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
      by_cases he : i.val ∈ I
      · exact congrFun (LinearMap.mem_ker.mp h₁) ⟨i,he⟩
      exact congrFun (LinearMap.mem_ker.mp h₂) ⟨i,i.property,he⟩
    rintro ⟨hx,h₀⟩
    have hz := LinearMap.mem_ker.mp h₀
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun hz ⟨i,hi i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun hz ⟨i,i.property.1⟩)⟩
  have h₁ := finrank_map_add_finrank_inf_ker (center U I) (restrictCoords (ZMod 2) (outside p T I))
  rw [hs,← finrank_sectionSpace_eq_finrank_inf_ker] at h₁
  have h₂ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) I)
  have h₃ := cutOrder_add_finrank_sectionSpace U (region p T)
  have h₄ := finrank_sectionSpace_add_finrank_project U (region p T)ᶜ
  rw [compl_compl] at h₄
  have h₅ := hp.card
  rw [Set.inter_eq_right.mpr hi,Nat.card_eq_fintype_card] at h₅
  have h₆ : project U I = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x,_,he⟩ := exists_zero_extension I y
    obtain ⟨z,⟨hz,_,hzx⟩,_⟩ := hp x
    exact mem_project.mpr ⟨z,hz,funext fun i ↦
      (hzx i ⟨hi i.property,i.property⟩).trans (congrFun he i)⟩
  change finrank (ZMod 2) (project U I) + finrank (ZMod 2) (center U I) = _ at h₂
  rw [h₆,finrank_top,finrank_pi] at h₂
  change finrank (ZMod 2) (project (center U I) (outside p T I)) + _ = _ at h₁
  omega

/-- If the exterior has full bit rank and is determined by the bit map,
every bit pattern occurs and different patterns have different readings. -/
theorem factor {α β : Type} [Fintype α] [Fintype β] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (g : (ι → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2))
    (r : (ι → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2))
    (hz : ∀ x ∈ B, g x = 0 → r x = 0)
    (hr : finrank (ZMod 2) (B.map r) = Fintype.card α) :
    B.map g = ⊤ ∧ ∃ E : (α → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2),
      Injective E ∧ ∀ x ∈ B, E (g x) = r x := by
  let f := g.domRestrict B
  let t := r.domRestrict B
  have hin : LinearMap.ker f ≤ LinearMap.ker t := fun x hx ↦
    LinearMap.mem_ker.mpr (hz x x.property (LinearMap.mem_ker.mp hx))
  have he : finrank (ZMod 2) (LinearMap.range t) = Fintype.card α := by
    unfold t
    rw [LinearMap.range_domRestrict]
    exact hr
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := t.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hin
  have h₄ := (LinearMap.range f).finrank_le
  rw [finrank_pi] at h₄
  have hker := Submodule.eq_of_le_of_finrank_eq hin (by omega)
  have htop : LinearMap.range f = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top,finrank_pi]
    omega
  obtain ⟨p,hp⟩ := f.exists_rightInverse_of_surjective htop
  have hi (x : α → ZMod 2) : f (p x) = x := DFunLike.congr_fun hp x
  refine ⟨by simpa only [f,LinearMap.range_domRestrict] using htop,t.comp p,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : p x ∈ LinearMap.ker t := LinearMap.mem_ker.mpr hx
    rw [← hker] at hz
    exact (hi x).symm.trans (LinearMap.mem_ker.mp hz)
  intro x hx
  let u : B := ⟨x,hx⟩
  have hz : p (f u) - u ∈ LinearMap.ker f :=
    LinearMap.mem_ker.mpr (by rw [map_sub,hi,sub_self])
  exact sub_eq_zero.mp ((map_sub t _ _).symm.trans (LinearMap.mem_ker.mp (hin hz)))

end GroupOptimization.DeltaModularIP.Shared.Block.Table

end

/-! # Constructing the table without changing any selected block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem buildTable :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C) (f : Bits ι T), Free B p T →
      (∀ c : ↥T, Bit B (fiber p c.val) (f c)) → ∃ I E, Table B p T f I E := by
  intro ι C _ _ U p T f hf hb
  obtain ⟨I,hi,hp⟩ := choose_eq U (region p T)ᶜ
  have he := (Table.outside_rank hi hp).trans hf
  rw [← Fintype.card_coe] at he
  obtain ⟨h,E,hinj,hread⟩ := Table.factor (center U I) (readBits f)
    (restrictCoords (ZMod 2) (outside p T I))
    (fun _ hx ↦ Table.external_zero hi hp hb hx) he
  refine ⟨I,E,hi,hinj,fun x hx i ↦ congrFun (hread x hx) i,?_⟩
  intro c x hx
  let b : ↥T → ZMod 2 := fun d ↦ if d = c then f d x else 0
  have hm : b ∈ (center U I).map (readBits f) := by rw [h]; trivial
  obtain ⟨z,hz,he⟩ := hm
  exact Table.restore hb hi c hx hz (fun d ↦ congrFun he d)

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Assigning blocks of order at most one

After clearing the private coordinates, a block has rank equal to its
order. A single live coordinate therefore detects every nonzero word
on a block of order one. Its representative in the simplification
decides which shore determines that block.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Module

variable {ι C : Type} [Fintype ι] [Fintype C]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I R : Set ι}

theorem Pivots.fiber_rank (hp : Pivots U p I) (c : C) :
    finrank (ZMod 2) (project (center U I) (fiber p c)) = cutOrder U (fiber p c) := by
  have whole : Whole p (fiber p c) := fun _ _ eq hi ↦ eq.symm.trans hi
  have rank := (clear_eq U p I _ hp whole).1
  rw [(hp c).card,← cutOrder_add_finrank_sectionSpace U] at rank
  exact Nat.add_right_cancel rank

private theorem determines_one {D : Set ι} (hr : Simplifies U R)
    (bound : finrank (ZMod 2) (project U D) ≤ 1) (A : Set R) :
    Determines U A D ∨ Determines U Aᶜ D := by
  classical
  by_cases h : Determines U A D
  · exact Or.inl h
  right
  unfold Determines at h
  push Not at h
  obtain ⟨x,hx,zero,i,hi,ne⟩ := h
  obtain ⟨j,hj,eq⟩ := (hr.cover i).resolve_left (fun all ↦ ne (all x hx))
  have outside : (⟨j,hj⟩ : R) ∈ Aᶜ := fun h ↦ ne ((eq x hx).trans (zero _ h))
  let r := restrictCoords (ZMod 2) D
  have live : r x ≠ 0 := fun e ↦ ne (congrFun e ⟨i,hi⟩)
  have span : Submodule.span (ZMod 2) {r x} = project U D := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_project.mpr ⟨x,hx,rfl⟩))
    rw [finrank_span_singleton live]
    exact bound
  intro y hy vanish k hk
  have mem : r y ∈ Submodule.span (ZMod 2) {r x} :=
    span.symm ▸ (show r y ∈ project U D from mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have prod : a * x i = 0 := (congrFun ha ⟨i,hi⟩).trans ((eq y hy).trans (vanish _ outside))
  have az : a = 0 := (mul_eq_zero.mp prod).resolve_right ne
  rw [az,zero_smul] at ha
  exact congrFun ha.symm ⟨k,hk⟩

theorem assigns_one {P : Set ι → Prop} (hp : Pivots U p I)
    (hr : Simplifies (center U I) R) (hb : Partition U P 1 p) (A : Set R) :
    Assigns (center U I) p A :=
  fun c ↦ determines_one hr ((hp.fiber_rank c).trans_le (hb c).1) A

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # The flag read from a staircase of exterior entries -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Chain

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

/-- Adjoin one word that reads one on every exterior slot except the
private basis. Pinning the final reference subtracts the same bit
from all the chosen exterior labels. -/
def extra (p : ι → C) (T : Finset C) (I : Set ι) : ι → ZMod 2 :=
  (outside p T I).indicator (fun _ ↦ 1)

theorem extra_out (i : outside p T I) : extra p T I i = 1 :=
  Set.indicator_of_mem i.property _

theorem extra_in {i : ι} (hi : i ∈ region p T) : extra p T I i = 0 :=
  Set.indicator_of_notMem (show i ∉ outside p T I from fun h ↦ h.1 hi) _

theorem extra_pin {i : ι} (hi : i ∈ I) : extra p T I i = 0 :=
  Set.indicator_of_notMem (show i ∉ outside p T I from fun h ↦ h.2 hi) _

def level (a : Fin n → ↥T) (b : Fin n → outside p T I)
    (r : outside p T I) (k : ℕ) : Set ι :=
  {i | i ∈ I ∨ i = r.val ∨
    (i ∈ region p T ∧ ∀ j : Fin n, k ≤ j.val → p i ≠ (a j).val) ∨
    ∃ j : Fin n, j.val < k ∧ (b j).val = i}

theorem monotone (a : Fin n → ↥T) (b : Fin n → outside p T I) (r : outside p T I) :
    Monotone (level a b r) := by
  rintro k l h i (hi | hi | ⟨hi,hs⟩ | ⟨j,hj,he⟩)
  · exact Or.inl hi
  · exact Or.inr (.inl hi)
  · exact Or.inr (.inr (.inl ⟨hi,fun j hj ↦ hs j (h.trans hj)⟩))
  exact Or.inr (.inr (.inr ⟨j,hj.trans_le h,he⟩))

theorem enters (hs : Stair E a b r) (j : Fin n) :
    (b j).val ∈ level a b r (j.val+1) \ level a b r j.val := by
  refine ⟨Or.inr (.inr (.inr ⟨j,Nat.lt_succ_self _,rfl⟩)),?_⟩
  rintro (hi | hi | ⟨hi,_⟩ | ⟨i,hi,he⟩)
  · exact (b j).property.2 hi
  · exact hs.last j (Subtype.ext hi)
  · exact (b j).property.1 hi
  exact (ne_of_lt hi) (congrArg Fin.val (hs.cols (Subtype.ext he)))

theorem fiber_enters (ht : Table U p T f I E) (hs : Stair E a b r) (j : Fin n)
    {i : ι} (hi : i ∈ fiber p (a j).val) :
    i ∈ level a b r (j.val+1) \ level a b r j.val := by
  have hm : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = (a j).val from hi]
    exact (a j).property
  refine ⟨Or.inr (.inr (.inl ⟨hm,?_⟩)),?_⟩
  · intro l hl he
    have hj : j = l := hs.rows (Subtype.ext ((Eq.symm hi).trans he))
    omega
  rintro (hx | rfl | ⟨_,h⟩ | ⟨k,_,rfl⟩)
  · exact ht.ext hx hm
  · exact r.property.1 hm
  · exact h j le_rfl hi
  exact (b k).property.1 hm

def reading (ht : Table U p T f I E) (hs : Stair E a b r) (j : Fin n) :
    ↥(fiber p (a j).val) ⊕ Unit → ↥(level a b r (j.val+1) \ level a b r j.val)
  | .inl i => ⟨i.val,fiber_enters ht hs j i.property⟩
  | .inr _ => ⟨(b j).val,enters hs j⟩

end GroupOptimization.DeltaModularIP.Shared.Block.Chain

end

/-! # The reference column makes each new exterior reading a boundary bit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Chain

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

variable (ht : Table U p T f I E) (hs : Stair E a b r)
    (hb : ∀ c : ↥T, Bit U (fiber p c.val) (f c))

include ht hs hb

theorem forward (j : Fin n)
    {x : ι → ZMod 2} (hx : x ∈ U ⊔ Submodule.span (ZMod 2) {extra p T I})
    (hz : ∀ i ∈ level a b r j.val, x i = 0) :
    ∃ y ∈ U, (∀ i ∈ fiber p (a j).val, x i = y i) ∧ x (b j) = f (a j) y := by
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  have he (i : ι) (hi : i ∈ region p T) : (y + s • extra p T I) i = y i := by
    rw [Pi.add_apply,Pi.smul_apply,extra_in hi,smul_zero,add_zero]
  have hp : y ∈ center U I := by
    refine ⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    have h := hz i (Or.inl i.property)
    rwa [Pi.add_apply,Pi.smul_apply,extra_pin i.property,smul_zero,add_zero] at h
  have hm (c : ↥T) {i : ι} (hi : i ∈ fiber p c.val) : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = c.val from hi]
    exact c.property
  have st := hs.step j (readBits f y) (by
    intro c hc
    by_contra hn
    apply hc
    apply (hb c).of_local_zero hy
    intro i hi
    rw [← he i (hm c hi)]
    refine hz i (Or.inr (.inr (.inl ⟨hm c hi,?_⟩)))
    exact fun l hl h ↦ hn ⟨l,hl,Subtype.ext (h.symm.trans hi)⟩)
  rw [ht.read y hp,ht.read y hp] at st
  refine ⟨y,hy,fun i hi ↦ he i (hm (a j) hi),?_⟩
  have h := hz r (Or.inr (.inl rfl))
  rw [Pi.add_apply,Pi.smul_apply,extra_out,smul_eq_mul,mul_one] at h ⊢
  rw [show s = - y r by exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)]
  rw [← sub_eq_add_neg]
  exact st

theorem backward (j : Fin n) {x : ι → ZMod 2} (hx : x ∈ U) :
    ∃ y ∈ U ⊔ Submodule.span (ZMod 2) {extra p T I},
    (∀ i ∈ level a b r j.val, y i = 0) ∧
    (∀ i ∈ fiber p (a j).val, y i = x i) ∧ y (b j) = f (a j) x := by
  obtain ⟨z,hz,he⟩ := ht.lift (a j) x hx
  have hm (c : ↥T) {i : ι} (hi : i ∈ fiber p c.val) : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = c.val from hi]
    exact c.property
  have same (i : ι) (hi : i ∈ fiber p (a j).val) : z i = x i :=
    (he i (hm _ hi)).trans (ite_eq_left hi)
  have bit : f (a j) z = f (a j) x := by
    have hz' := (hb (a j)).of_local_zero (U.sub_mem hz.1 hx) (fun i hi ↦
      sub_eq_zero.mpr (same i hi))
    rwa [map_sub,sub_eq_zero] at hz'
  have only (c : ↥T) (hc : readBits f z c ≠ 0) : a j = c := by
    by_contra hn
    apply hc
    apply (hb c).of_local_zero hz.1
    intro i hi
    rw [he i (hm _ hi),ite_eq_right]
    exact fun hi' ↦ hn (Subtype.ext (hi'.symm.trans hi))
  let y := z - z r • extra p T I
  have at_col (l : Fin n) (hl : l ≤ j) : y (b l) = f (a l) z := by
    have hs' := hs.step l (readBits f z) fun c hc ↦ ⟨j,hl,only c hc⟩
    rw [ht.read z hz,ht.read z hz] at hs'
    simp only [y,Pi.sub_apply,Pi.smul_apply,extra_out,smul_eq_mul,mul_one]
    exact hs'
  have at_in (i : ι) (hi : i ∈ region p T) : y i = z i := by
    simp [y,extra_in hi]
  refine ⟨y,sub_mem (Submodule.mem_sup_left hz.1)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))),
    ?_,fun i hi ↦ (at_in i (hm _ hi)).trans (same i hi),(at_col j le_rfl).trans bit⟩
  rintro i (hi | rfl | ⟨hi,h⟩ | ⟨l,hl,rfl⟩)
  · simpa [y,extra_pin hi] using
      (show z i = 0 from congrFun (LinearMap.mem_ker.mp hz.2) ⟨i,hi⟩)
  · simp [y,extra_out]
  · rw [at_in _ hi,he _ hi,ite_eq_right (h j le_rfl)]
  rw [at_col _ (Nat.le_of_lt hl)]
  exact by_contra fun h ↦ (ne_of_lt hl) (congrArg Fin.val (hs.rows (only (a l) h)).symm)

end GroupOptimization.DeltaModularIP.Shared.Block.Chain

end

/-! # Each step reads a nonregular augmentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

open GroupOptimization.DeltaModularIP.Shared.Flag Replication

namespace Chain

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

variable (ht : Table U p T f I E) (hs : Stair E a b r)
    (hb : ∀ c : ↥T, Bit U (fiber p c.val) (f c))

include hb in
theorem read_layer (j : Fin n) :
    copies (grade (U ⊔ Submodule.span (ZMod 2) {extra p T I})
      (level a b r j.val) (level a b r (j.val+1))) (reading ht hs j) =
      U.map (label (fiber p (a j).val) (f (a j))) := by
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_copies.mp hv
    obtain ⟨x,hx,hz,he⟩ := mem_grade.mp hw
    obtain ⟨y,hy,hi,hl⟩ := forward ht hs hb j hx hz
    refine ⟨y,hy,funext fun i ↦ ?_⟩
    rcases i with i | ⟨⟩
    · exact (hi i i.property).symm.trans (he (reading ht hs j (.inl i)))
    exact hl.symm.trans (he (reading ht hs j (.inr ())))
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hz,he,hl⟩ := backward ht hs hb j hx
  refine mem_copies.mpr ⟨_,mem_grade.mpr ⟨y,hy,hz,fun _ ↦ rfl⟩,funext fun i ↦ ?_⟩
  rcases i with i | ⟨⟩
  · exact he i i.property
  exact hl

end Chain

theorem tableBound :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C) (f : Bits ι T) (I E) (n : ℕ)
      (a : Fin n → ↥T) (b : Fin n → outside p T I) (r : outside p T I),
      Table B p T f I E → Stair E a b r →
      (∀ c : ↥T, Bit B (fiber p c.val) (f c)) →
      (∀ c : ↥T, ¬ Regular (B.map (label (fiber p c.val) (f c)))) →
      n ≤ Flag.nonregularity B + 1 := by
  intro ι C _ _ B p T f I E n a b r ht hs hb hn
  refine le_trans ?_ (Flag.adjoin_le B (Chain.extra p T I))
  refine Flag.chain_le _ _ n (Chain.monotone a b r) ?_
  intro j hj hr
  let i : Fin n := ⟨j,hj⟩
  apply hn (a i)
  rw [← Chain.read_layer ht hs hb i]
  exact Replication.regular _ hr

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Maximizing private rank in a tangle partition

The singleton partition is feasible. Maximizing the number of private
slots rules out a cut of whole blocks on which both shores gain private
rank, since one shore is small and can be merged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {P : Set ι → Prop} {h : ℕ}

theorem max_pivots (t : Flag.Tangle U h P) (pos : 1 ≤ h) :
    ∃ (p : ι → ι) (I : Set ι), Partition U P h p ∧ Pivots U p I ∧
      ∀ X, Whole p X → cutOrder U X ≤ h → PrivateGain U I X → ¬ PrivateGain U I Xᶜ := by
  have start : Partition U P h (id : ι → ι) := by
    intro i
    change cutOrder U {i} ≤ h ∧ P {i}
    exact ⟨(cutOrder_le_card U {i}).trans (by simpa using pos),t.single i⟩
  obtain ⟨J,hJ⟩ := pivots_exists U (id : ι → ι)
  let feasible := univ.filter fun K : Set ι ↦ ∃ p : ι → ι, Partition U P h p ∧ Pivots U p K
  have ne : feasible.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,id,start,hJ⟩⟩
  obtain ⟨I,hi,best⟩ := feasible.exists_max_image (fun K ↦ Nat.card K) ne
  obtain ⟨p,hb,hp⟩ := (mem_filter.mp hi).2
  have stop {X : Set ι} (hs : Whole p X) (hc : cutOrder U X ≤ h)
      (hg : PrivateGain U I X) (hx : P X) : False := by
    obtain ⟨q,K,hq,hk,lt⟩ := merge_one hp hb hs hg hc hx t.empty
    exact lt.not_ge (best K (mem_filter.mpr ⟨mem_univ _,q,hq,hk⟩))
  refine ⟨p,I,hb,hp,?_⟩
  intro X hs hc hg hg'
  apply stop hs hc hg
  exact (t.orient X hc).mpr (stop hs.compl (by rw [cutOrder_compl]; exact hc) hg')

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Simplifying the center of a partition

Keep one original label for each nonzero coordinate functional. Recover
all live coordinates by copying and reinsert the zero coordinates as a
zero summand. Taking the section on the unpinned labels first exhibits
the simplified center as a minor up to a bijection.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Replication

variable {ι κ : Type}

private theorem representatives (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ R, Simplifies U R := by
  let col := fun (i : ι) (x : U) ↦ x.val i
  let T := {w : U → ZMod 2 // w ≠ 0 ∧ w ∈ Set.range col}
  choose c hc using fun w : T ↦ w.property.2
  refine ⟨Set.range c,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp w.property.1
    refine ⟨x.val,x.property,?_⟩
    change col (c w) x ≠ 0
    rw [hc]
    exact hx
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ eq
    have same : col (c v) = col (c w) := funext fun x ↦ eq x.val x.property
    rw [hc,hc] at same
    exact congrArg c (Subtype.ext same)
  intro i
  by_cases zero : col i = 0
  · exact .inl fun x hx ↦ congrFun zero ⟨x,hx⟩
  let w : T := ⟨col i,zero,i,rfl⟩
  exact .inr ⟨c w,Set.mem_range_self w,fun x hx ↦ (congrFun (hc w) ⟨x,hx⟩).symm⟩

private theorem distance_eq [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {R : Set ι} (h : Simplifies U R) :
    regularDistance (project U R) = regularDistance U := by
  classical
  let S := {i | ∃ x ∈ U, x i ≠ 0}
  have zero (x) (hx : x ∈ U) (i : ↥(Sᶜ)) : x i.val = 0 :=
    Classical.byContradiction fun ne ↦ i.property ⟨x,hx,ne⟩
  have padded : U = cutSum S (project U S) ⊥ := by
    ext x
    rw [mem_cutSum,Submodule.mem_bot]
    constructor
    · intro hx
      exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,funext (zero x hx)⟩
    rintro ⟨⟨y,hy,eq⟩,off⟩
    have he : y = x := by
      funext i
      by_cases hi : i ∈ S
      · exact congrFun eq ⟨i,hi⟩
      exact (zero y hy ⟨i,hi⟩).trans (congrFun off ⟨i,hi⟩).symm
    exact he ▸ hy
  have cover (i : S) : ∃ j : R, ∀ x ∈ U, x i.val = x j.val := by
    obtain ⟨x,hx,ne⟩ := i.property
    obtain ⟨j,hj,eq⟩ := (h.cover i.val).resolve_left fun hz ↦ ne (hz x hx)
    exact ⟨⟨j,hj⟩,eq⟩
  choose p hp using cover
  have copy : project U S = copies (project U R) p := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_copies.mpr ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,funext fun i ↦ (hp i x hx).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact mem_project.mpr ⟨x,hx,funext fun i ↦ hp i x hx⟩
  refine le_antisymm (regularDistance_project_le U R) ?_
  have bound := regularDistance_cutSum_le S (project U S) ⊥
  rw [← padded,regular_bot.zero,add_zero,copy] at bound
  exact bound.trans (regularDistance_copies_le p _)

private theorem center_minor (B : Submodule (ZMod 2) (ι → ZMod 2)) {I R : Set ι}
    (h : Simplifies (center B I) R) : HasMinor B (project (center B I) R) := by
  have survives (i : R) : i.val ∈ Iᶜ := by
    obtain ⟨x,hx,ne⟩ := h.live i.val i.property
    exact fun hi ↦ ne (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i.val,hi⟩)
  let T : Set ↥(Iᶜ) := Subtype.val ⁻¹' R
  let e : R ≃ T :=
    { toFun := fun i ↦ ⟨⟨i.val,survives i⟩,i.property⟩
      invFun := fun j ↦ ⟨j.val.val,j.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨_,_,.project (.sectionSpace .refl Iᶜ) T,e,?_⟩
  rw [sectionSpace,compl_compl,copies,project,project,← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

theorem simplify_eq :
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (I : Set ι),
      (∃ R, Simplifies (center B I) R) ∧
      ∀ R, Simplifies (center B I) R →
        regularDistance (project (center B I) R) = regularDistance (center B I) ∧
        HasMinor B (project (center B I) R) := by
  intro ι _ B I
  exact ⟨representatives _,fun R h ↦ ⟨distance_eq h,center_minor B h⟩⟩

private theorem card_preimage {η : Type} (e : κ ≃ η) (S : Set η) :
    Nat.card ↥(e ⁻¹' S) = Nat.card S :=
  Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ S)))

variable [Fintype ι] [Fintype κ] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {a : ℕ}

theorem threeTest_hasMinor (h : Flag.ThreeTest U a) (hm : HasMinor U V)
    (hv : ThreeConnected V) : regularDistance V ≤ a := by
  obtain ⟨η,W,minor,e,rfl⟩ := hm
  have := minor.finite
  let := Fintype.ofFinite η
  rw [regularDistance_copies e.surjective]
  refine h W minor ⟨hv.1.trans_eq (Fintype.card_congr e),fun S ↦ ?_⟩
  have cut := hv.2 (e ⁻¹' S)
  rwa [cutOrder_equiv,← Set.preimage_compl,card_preimage,card_preimage] at cut

theorem internalTest_hasMinor (h : Flag.InternalTest U a) (hm : HasMinor U V)
    (hv : InternalFour V) : regularDistance V ≤ a := by
  obtain ⟨η,W,minor,e,rfl⟩ := hm
  have := minor.finite
  let := Fintype.ofFinite η
  rw [regularDistance_copies e.surjective]
  refine h W minor ⟨hv.1.trans_eq (Fintype.card_congr e),fun S ↦ ?_⟩
  have cut := hv.2 (e ⁻¹' S)
  rwa [cutOrder_equiv,← Set.preimage_compl,card_preimage,card_preimage] at cut

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # The order-one reduction

For cuts of order at most one, a simple shore with more labels than
the cut order has larger projection rank. A violation of three-connectivity
would thus lift to a cut excluded by maximality of private rank.
This is the order-one case.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Module
open scoped Classical

private theorem pow_le {n m : ℕ} (small : n < 2) (lt : n < m) : 2 ^ n ≤ m := by
  interval_cases n <;> norm_num <;> omega

/-- Empty fibers do not contribute private rank. All other blocks are
represented by a tag in the original ground set. -/
theorem orderOne :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
      Flag.Tangle U 1 P →
      ∃ (p : ι → ι) (I : Set ι), Partition U P 1 p ∧ Pivots U p I ∧
        ∀ R, Simplifies (center U I) R → 4 ≤ Nat.card R →
          ThreeConnected (project (center U I) R) := by
  intro ι _ U P t
  obtain ⟨p,I,hb,hp,stop⟩ := max_pivots t le_rfl
  refine ⟨p,I,hb,hp,?_⟩
  intro R hr large
  rw [Nat.card_eq_fintype_card] at large
  refine ⟨large,?_⟩
  intro A
  let K := project (center U I) R
  by_contra! bad
  obtain ⟨low,left,right⟩ := (show cutOrder K A < 2 ∧ cutOrder K A < Nat.card A ∧
      cutOrder K A < Nat.card ↥(Aᶜ : Set R) from by simpa only [lt_min_iff] using bad)
  have gap := hr.simple.rank_gap (X := A) (pow_le low left)
  have opp := hr.simple.rank_gap (X := Aᶜ) (by rw [cutOrder_compl]; exact pow_le low right)
  rw [cutOrder_compl] at opp
  obtain ⟨X,hx,hc,hg,hg',_⟩ := lift_eq U p I R A hp hr (assigns_one hp hr hb A) gap opp
  exact stop X hx (hc.trans (show cutOrder K A ≤ 1 by omega)) hg hg'

theorem centerOne :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
      (a : ℕ), Flag.Tangle U 1 P → Flag.ThreeTest U a →
      ∃ (p : ι → ι) (I : Set ι), Partition U P 1 p ∧ Pivots U p I ∧
        regularDistance (center U I) ≤ max 1 a := by
  intro ι _ U P a t test
  obtain ⟨p,I,hb,hp,conn⟩ := orderOne U P t
  obtain ⟨⟨R,hr⟩,simpR⟩ := simplify_eq U I
  obtain ⟨dist,minor⟩ := simpR R hr
  refine ⟨p,I,hb,hp,?_⟩
  rw [← dist]
  by_cases large : 4 ≤ Nat.card R
  · exact (threeTest_hasMinor test minor (conn R hr large)).trans (le_max_right ..)
  rw [Nat.card_eq_fintype_card] at large
  have := regularDistance_le_finrank (project (center U I) R)
  have := regularDistance_le_corank (project (center U I) R)
  omega

theorem orderOneReduction :
    open Finset Matrix Function in
    RestoreBlocks → Flag.RestoreOne := by
  intro restore k a
  obtain ⟨b,bound⟩ := restore k (max 1 a)
  refine ⟨1,b,le_rfl,?_⟩
  intro ι _ U P hk test t small
  obtain ⟨p,I,hb,hp,hd⟩ := centerOne U P a t test
  refine bound U p I hk ?_ hp hd
  exact fun c ↦ ⟨(hb c).1,small _ (hb c).1 (hb c).2⟩

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Independent summands on disjoint subsets of the labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Replacement

open Binary Module
open scoped Classical

abbrev Space (ι : Type) := Submodule (ZMod 2) (ι → ZMod 2)

variable {ι : Type} {S T : Set ι} {P Q : Space ι}

def On (P : Space ι) (S : Set ι) : Prop := ∀ x ∈ P, ∀ i ∉ S, x i = 0

def pad (S : Set ι) (V : Space S) : Space ι := cutSum S V ⊥

theorem mem_pad {V : Space S} {x : ι → ZMod 2} :
    x ∈ pad S V ↔ restrictCoords (ZMod 2) S x ∈ V ∧ ∀ i ∉ S, x i = 0 := by
  rw [pad,mem_cutSum,Submodule.mem_bot]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h _ i.property⟩

theorem pad_on (S : Set ι) (V : Space S) : On (pad S V) S :=
  fun _ hx ↦ (mem_pad.mp hx).2

theorem on_section (B : Space ι) (S : Set ι) : pad S (sectionSpace B S) ≤ B := by
  intro x hx
  obtain ⟨mem,zero⟩ := mem_pad.mp hx
  obtain ⟨y,hy,h₀,h₁⟩ := mem_sectionSpace.mp mem
  have eq : y = x := by
    funext i
    by_cases hi : i ∈ S
    · exact congrFun h₁ ⟨i,hi⟩
    exact (congrFun h₀ ⟨i,hi⟩).trans (zero i hi).symm
  exact eq ▸ hy

theorem On.le_section (h : On P S) (le : P ≤ Q) : P ≤ pad S (sectionSpace Q S) := by
  intro x hx
  exact mem_pad.mpr ⟨mem_sectionSpace.mpr ⟨x,le hx,funext fun i ↦ h x hx _ i.property,rfl⟩,
    h x hx⟩

theorem On.sup (h : On P S) (g : On Q T) : On (P ⊔ Q) (S ∪ T) := by
  intro x hx i hi
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Pi.add_apply,h y hy i (fun a ↦ hi (.inl a)),g z hz i (fun a ↦ hi (.inr a)),zero_add]

theorem On.cut (h : On P S) (g : On Q T) (d : Disjoint S T) :
    P ⊔ Q = cutSum S (project P S) (project Q Sᶜ) := by
  have other (z) (hz : z ∈ Q) (i) (hi : i ∈ S) : z i = 0 :=
    g z hz i (fun ht ↦ Set.disjoint_left.mp d hi ht)
  ext x
  rw [mem_cutSum]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨mem_project.mpr ⟨y,hy,?_⟩,mem_project.mpr ⟨z,hz,?_⟩⟩
    · funext i
      simp [other z hz _ i.property]
    funext i
    simp [h y hy _ i.property]
  rintro ⟨h₁,h₂⟩
  obtain ⟨y,hy,ey⟩ := mem_project.mp h₁
  obtain ⟨z,hz,ez⟩ := mem_project.mp h₂
  refine Submodule.mem_sup.mpr ⟨y,hy,z,hz,?_⟩
  funext i
  by_cases hi : i ∈ S
  · rw [Pi.add_apply,other z hz i hi,add_zero]
    exact congrFun ey ⟨i,hi⟩
  rw [Pi.add_apply,h y hy i hi,zero_add]
  exact congrFun ez ⟨i,hi⟩

variable [Fintype ι]

theorem pad_rank (S : Set ι) (V : Space S) : finrank (ZMod 2) (pad S V) =
    finrank (ZMod 2) V := by
  rw [pad,finrank_cutSum,finrank_bot,add_zero]

theorem On.rank (h : On P S) (g : On Q T) (d : Disjoint S T) :
    finrank (ZMod 2) ↥(P ⊔ Q) = finrank (ZMod 2) P + finrank (ZMod 2) Q := by
  have eq : P ⊓ Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i ∈ S
    · exact g x hx.2 i (fun ht ↦ Set.disjoint_left.mp d hi ht)
    exact h x hx.1 i hi
  have rank := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [eq,finrank_bot,add_zero] at rank

theorem On.regular (h : On P S) (g : On Q T) (d : Disjoint S T)
    (hp : Regular P) (hq : Regular Q) : Regular (P ⊔ Q) := by
  rw [h.cut g d]
  exact (hp.project _).cutSum (hq.project _)

omit [Fintype ι] in
theorem On.rank_project (h : On P S) :
    finrank (ZMod 2) (project P S) = finrank (ZMod 2) P := by
  have inj : Function.Injective ((restrictCoords (ZMod 2) S).comp P.subtype) := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun he ⟨i,hi⟩
    exact (h _ x.property i hi).trans (h _ y.property i hi).symm
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_comp, Submodule.range_subtype] at rank

end GroupOptimization.DeltaModularIP.Shared.Block.Replacement

end

/-! # Products of spaces on the fibers of a partition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Replacement

open Binary Module Finset
open scoped Classical

variable {ι C : Type} (p : ι → C) (T : Finset C) (M : ∀ c, Space (fiber p c))

def pack : Space ι := T.sup fun c ↦ pad (fiber p c) (M c)

theorem pack_on : On (pack p T M) (region p T) := by
  have le : pack p T M ≤ LinearMap.ker (restrictCoords (ZMod 2) (region p T)ᶜ) := by
    apply Finset.sup_le
    intro c hc x hx
    refine LinearMap.mem_ker.mpr (funext fun i ↦ (mem_pad.mp hx).2 _ fun hi ↦ ?_)
    exact i.property (show p i.val ∈ T from (show p i.val = c from hi).symm ▸ hc)
  exact fun _ hx i hi ↦ congrFun (LinearMap.mem_ker.mp (le hx)) ⟨i,hi⟩

theorem pack_read {x : ι → ZMod 2} (hx : x ∈ pack p T M) (c : C) :
    restrictCoords (ZMod 2) (fiber p c) x ∈ M c := by
  have le : pack p T M ≤ (M c).comap (restrictCoords (ZMod 2) (fiber p c)) := by
    apply Finset.sup_le
    intro d _ y hy
    rw [Submodule.mem_comap]
    by_cases he : d = c
    · subst d
      exact (mem_pad.mp hy).1
    have zero : restrictCoords (ZMod 2) (fiber p c) y = 0 := by
      funext i
      exact (mem_pad.mp hy).2 _ (fun hi ↦ he ((show p i.val = d from hi).symm.trans i.property))
    rw [zero]
    exact (M c).zero_mem
  exact le hx

theorem pack_indicator {x : ι → ZMod 2}
    (h : ∀ c ∈ T, restrictCoords (ZMod 2) (fiber p c) x ∈ M c) :
    (region p T).indicator x ∈ pack p T M := by
  have eq : (region p T).indicator x = ∑ c ∈ T, (fiber p c).indicator x := by
    funext i
    simp only [Finset.sum_apply]
    by_cases hi : p i ∈ T
    · rw [sum_eq_single_of_mem (p i) hi (fun c _ ne ↦
        Set.indicator_of_notMem (show i ∉ fiber p c from Ne.symm ne) x)]
      exact (Set.indicator_of_mem (show i ∈ region p T from hi) x).trans
        (Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl) x).symm
    rw [sum_eq_zero (fun c hc ↦ Set.indicator_of_notMem
      (show i ∉ fiber p c from fun he ↦ hi ((show p i = c from he).symm ▸ hc)) x)]
    exact Set.indicator_of_notMem (show i ∉ region p T from hi) x
  rw [eq]
  refine (pack p T M).sum_mem fun c hc ↦ ?_
  have le : pad (fiber p c) (M c) ≤ pack p T M :=
    Finset.le_sup (f := fun i ↦ pad (fiber p i) (M i)) hc
  apply le
  refine mem_pad.mpr ⟨?_,fun _ hn ↦ Set.indicator_of_notMem hn x⟩
  have same : restrictCoords (ZMod 2) (fiber p c) ((fiber p c).indicator x) =
      restrictCoords (ZMod 2) (fiber p c) x := funext fun i ↦ Set.indicator_of_mem i.property x
  rw [same]
  exact h c hc

theorem pack_sections_le (B : Space ι) :
    pack p T (fun c ↦ sectionSpace B (fiber p c)) ≤ B :=
  Finset.sup_le fun c _ ↦ on_section B (fiber p c)

private theorem dis_insert {c} (hc : c ∉ T) : Disjoint (fiber p c) (region p T) := by
  exact Set.disjoint_left.mpr fun i hi ht ↦ hc ((show p i = c from hi) ▸ (show p i ∈ T from ht))

variable [Fintype ι]

theorem pack_rank : finrank (ZMod 2) (pack p T M) = ∑ c ∈ T, finrank (ZMod 2) (M c) := by
  induction T using Finset.induction_on with
  | empty => rw [pack,Finset.sup_empty,finrank_bot,sum_empty]
  | @insert c T hc ih =>
    rw [pack,Finset.sup_insert,sum_insert hc]
    change finrank (ZMod 2) ↥(pad (fiber p c) (M c) ⊔ pack p T M) = _
    rw [(pad_on _ _).rank (pack_on p T M) (dis_insert p T hc),pad_rank,ih]

theorem pack_regular (reg : ∀ c ∈ T, Regular (M c)) : Regular (pack p T M) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [pack,Finset.sup_empty]
    exact regular_bot
  | @insert c T hc ih =>
    rw [pack,Finset.sup_insert]
    exact (pad_on _ _).regular (pack_on p T M) (dis_insert p T hc)
      ((reg c (mem_insert_self _ _)).cutSum regular_bot)
      (ih fun d hd ↦ reg d (mem_insert_of_mem hd))

end GroupOptimization.DeltaModularIP.Shared.Block.Replacement

end

/-! # A joint exterior projection with two independent interior spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block.Replacement

open Binary Module Finset
open scoped Classical

variable {ι C : Type} {S T : Set ι} {P Q : Space ι}

theorem On.indicator (h : On P S) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) S x ∈ project P S ↔ S.indicator x ∈ P := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_project.mp hx
    have ey : y = S.indicator x := by
      funext i
      by_cases hi : i ∈ S
      · rw [Set.indicator_of_mem hi]
        exact congrFun eq ⟨i,hi⟩
      rw [Set.indicator_of_notMem hi,h y hy i hi]
    exact ey ▸ hy
  intro hx
  exact mem_project.mpr ⟨_,hx,funext fun i ↦ Set.indicator_of_mem i.property x⟩

theorem On.split (h : On P S) (g : On Q T) (d : Disjoint S T) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) (S ∪ T) x ∈ project (P ⊔ Q) (S ∪ T) ↔
      S.indicator x ∈ P ∧ T.indicator x ∈ Q := by
  rw [(h.sup g).indicator]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp hx
    have left : S.indicator x = y := by
      funext i
      have ei := congrFun eq i
      by_cases hi : i ∈ S
      · rw [Pi.add_apply,g z hz i (fun ht ↦ Set.disjoint_left.mp d hi ht),add_zero,
          Set.indicator_of_mem (show i ∈ S ∪ T from .inl hi)] at ei
        rw [Set.indicator_of_mem hi,ei]
      rw [Set.indicator_of_notMem hi,h y hy i hi]
    have right : T.indicator x = z := by
      funext i
      have ei := congrFun eq i
      by_cases hi : i ∈ T
      · rw [Pi.add_apply,h y hy i (fun hs ↦ Set.disjoint_left.mp d hs hi),zero_add,
          Set.indicator_of_mem (show i ∈ S ∪ T from .inr hi)] at ei
        rw [Set.indicator_of_mem hi,ei]
      rw [Set.indicator_of_notMem hi,g z hz i hi]
    rwa [left,right,and_iff_right hy]
  rintro ⟨hx,hy⟩
  rw [Set.indicator_union_of_disjoint d]
  exact Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩

theorem pack_iff (p : ι → C) (T : Finset C) (M : ∀ c, Space (fiber p c))
    (x : ι → ZMod 2) :
    (region p T).indicator x ∈ pack p T M ↔
      ∀ c ∈ T, restrictCoords (ZMod 2) (fiber p c) x ∈ M c := by
  refine ⟨fun hx c hc ↦ ?_,pack_indicator p T M⟩
  have eq : restrictCoords (ZMod 2) (fiber p c) ((region p T).indicator x) =
      restrictCoords (ZMod 2) (fiber p c) x := by
    funext i
    have hi : p i.val = c := i.property
    exact Set.indicator_of_mem (show i.val ∈ region p T from
      (show p i.val ∈ T from hi.symm ▸ hc)) x
  rw [← eq]
  exact pack_read p T M hx c

def assemble (B : Space ι) (S T : Set ι) (P Q : Space ι) : Space ι :=
  cutSum (S ∪ T) (project (P ⊔ Q) (S ∪ T)) (project B (S ∪ T)ᶜ)

theorem mem_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T)
    (x : ι → ZMod 2) :
    x ∈ assemble B S T P Q ↔
      restrictCoords (ZMod 2) (S ∪ T)ᶜ x ∈ project B (S ∪ T)ᶜ ∧
      S.indicator x ∈ P ∧ T.indicator x ∈ Q := by
  rw [assemble,mem_cutSum,h.split g d,and_comm]

variable [Fintype ι]

theorem rank_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T) :
    finrank (ZMod 2) (assemble B S T P Q) = finrank (ZMod 2) P +
      finrank (ZMod 2) Q + finrank (ZMod 2) (project B (S ∪ T)ᶜ) := by
  rw [assemble,finrank_cutSum,(h.sup g).rank_project,h.rank g d]

theorem cost_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T)
    (hp : Regular P) (hq : Regular Q) :
    regularDistance (assemble B S T P Q) ≤ regularDistance (project B (S ∪ T)ᶜ) := by
  apply (regularDistance_cutSum_le _ _ _).trans
  rw [((h.regular g d hp hq).project _).zero,zero_add]

end GroupOptimization.DeltaModularIP.Shared.Block.Replacement

end

/-! # Replacing the two families at cost at most twice the budget

Enlarge the replacement by allowing the whole joint projection on H.
The enlargement contains the original space as well. Its excess over
the replacement is at most q. Its excess over the original is at most
2q because the joint section contains both the separate H sections
and the joint L section on disjoint coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Module Finset
open scoped Classical

namespace Replacement

variable {ι : Type} [Fintype ι] {P Q : Space ι} {S T : Set ι}

theorem distance_assemble (B : Space ι) (h : On P S) (g : On Q T)
    (d : Disjoint S T) (sub : P ≤ B) (read : ∀ x ∈ B, T.indicator x ∈ Q)
    {q : ℕ} (left : finrank (ZMod 2) (project B S) ≤ finrank (ZMod 2) P + q)
    (right : finrank (ZMod 2) Q ≤ finrank (ZMod 2) (sectionSpace B T) + q) :
    distance B (assemble B S T P Q) ≤ 2 * q := by
  let V := assemble B S T P Q
  let Y := assemble B S T (pad S (project B S)) Q
  have onS := pad_on S (project B S)
  have inside : P ≤ pad S (project B S) := fun x hx ↦
    mem_pad.mpr ⟨mem_project.mpr ⟨x,sub hx,rfl⟩,h x hx⟩
  have bound : B ⊔ V ≤ Y := by
    apply sup_le
    · intro x hx
      refine (mem_assemble B onS g d x).mpr ⟨mem_project.mpr ⟨x,hx,rfl⟩,?_,read x hx⟩
      refine mem_pad.mpr ⟨mem_project.mpr ⟨x,hx,?_⟩,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
      exact funext fun i ↦ (Set.indicator_of_mem i.property x).symm
    intro x hx
    obtain ⟨out,hx₁,hx₂⟩ := (mem_assemble B h g d x).mp hx
    exact (mem_assemble B onS g d x).mpr ⟨out,inside hx₁,hx₂⟩
  have onT := pad_on T (sectionSpace B T)
  have joint := Submodule.finrank_mono ((h.sup onT).le_section
    (sup_le sub (on_section B T)))
  rw [h.rank onT d,pad_rank,pad_rank] at joint
  have upper := Submodule.finrank_mono bound
  unfold Y at upper
  rw [rank_assemble B onS g d,pad_rank] at upper
  have total := finrank_sectionSpace_add_finrank_project B (S ∪ T)
  have overlap := Submodule.finrank_sup_add_finrank_inf_eq B V
  have rank : finrank (ZMod 2) V = _ := rank_assemble B h g d
  change distance B V ≤ _
  rw [distance_le_iff]
  omega

end Replacement

open Replacement

theorem replace_eq :
    open Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (H L : Finset C) (q : ℕ), Disjoint H L → Sides B p H L q →
      (∀ c ∈ H, Regular (sectionSpace B (fiber p c))) →
      (∀ c ∈ L, Regular (project B (fiber p c))) →
      ∃ V, Replaced B p H L V ∧ distance B V ≤ 2 * q ∧
        regularDistance V ≤ regularDistance (project B (region p (H ∪ L))ᶜ) := by
  intro ι C _ _ B p H L q dis sides regH regL
  let M := fun c ↦ sectionSpace B (fiber p c)
  let N := fun c ↦ project B (fiber p c)
  have h := pack_on p H M
  have g := pack_on p L N
  have d : Disjoint (region p H) (region p L) :=
    Set.disjoint_left.mpr fun _ hi hj ↦ Finset.disjoint_left.mp dis hi hj
  have union : region p (H ∪ L) = region p H ∪ region p L := by
    ext i
    simp [region]
  refine ⟨assemble B (region p H) (region p L) (pack p H M) (pack p L N),?_,?_,?_⟩
  · intro x
    rw [union,mem_assemble B h g d,pack_iff,pack_iff]
  · refine distance_assemble B h g d (pack_sections_le p H B) ?_ ?_ ?_
    · exact fun x hx ↦ pack_indicator p L N (fun _ _ ↦ mem_project.mpr ⟨x,hx,rfl⟩)
    · rw [pack_rank]
      exact sides.1
    rw [pack_rank]
    exact sides.2
  rw [union]
  exact cost_assemble B h g d (pack_regular p H M regH) (pack_regular p L N regL)

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Selecting a maximal free family of order-one blocks

Projection rank is submodular and section rank is supermodular. Each block
outside a maximal free family either adds at most its section rank to the
projection, or adds at least its projection rank to the section. We sum
these inequalities separately to obtain the two sides.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Module Binary
open scoped Classical

variable {ι C : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)

namespace Selection

def proj (D : Set ι) := finrank (ZMod 2) (project U D)
def sect (D : Set ι) := finrank (ZMod 2) (sectionSpace U D)

def r (T : Finset C) := proj U (region p T)
def s (T : Finset C) := sect U (region p T)

omit [Fintype ι] in
theorem single (c : C) : region p {c} = fiber p c := by
  simp [region, fiber]

theorem rank (T : Finset C) : cutOrder U (region p T) + s U p T = r U p T :=
  cutOrder_add_finrank_sectionSpace U _

theorem zero : r U p ∅ = 0 ∧ s U p ∅ = 0 := by
  have h : r U p ∅ = 0 := by
    rw [r, show region p ∅ = ∅ by simp [region]]
    exact Nat.eq_zero_of_le_zero (by simpa [proj] using (project U (∅ : Set ι)).finrank_le)
  exact ⟨h, by have := rank U p ∅; omega⟩

theorem sub_super (A B : Finset C) :
    r U p (A ∪ B) + r U p (A ∩ B) ≤ r U p A + r U p B ∧
    s U p A + s U p B ≤ s U p (A ∪ B) + s U p (A ∩ B) := by
  have hu : region p (A ∪ B) = region p A ∪ region p B := by ext; simp [region]
  have hi : region p (A ∩ B) = region p A ∩ region p B := by ext; simp [region]
  unfold r s
  rw [hu, hi]
  refine ⟨finrank_project_submodular U _ _, ?_⟩
  unfold sect
  have h := finrank_project_submodular U (region p A)ᶜ (region p B)ᶜ
  change proj U _ + proj U _ ≤ proj U _ + proj U _ at h
  rw [← Set.compl_inter, ← Set.compl_union] at h
  unfold proj at h
  have := finrank_sectionSpace_add_finrank_project U (region p A)
  have := finrank_sectionSpace_add_finrank_project U (region p B)
  have := finrank_sectionSpace_add_finrank_project U (region p A ∪ region p B)
  have := finrank_sectionSpace_add_finrank_project U (region p A ∩ region p B)
  omega

theorem insert_rank {c : C} {T : Finset C} (hc : c ∉ T) :
    r U p (insert c T) ≤ r U p {c} + r U p T ∧
    s U p {c} + s U p T ≤ s U p (insert c T) := by
  have h := sub_super U p {c} T
  have hi : ({c} : Finset C) ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_singleton_left.mpr hc)
  rw [singleton_union, hi, (zero U p).1, (zero U p).2, add_zero, add_zero] at h
  exact h

omit [Fintype ι] in
theorem insert_sum {c : C} {T : Finset C} (hc : c ∉ T) :
    projectionRank U p (insert c T) = r U p {c} + projectionRank U p T ∧
    sectionRank U p (insert c T) = s U p {c} + sectionRank U p T := by
  rw [r, s, single]
  simp [projectionRank, sectionRank, sum_insert hc, proj, sect]

end Selection

open Selection

theorem rank_bounds (T : Finset C) :
    finrank (ZMod 2) (project U (region p T)) ≤ projectionRank U p T ∧
    sectionRank U p T ≤ finrank (ZMod 2) (sectionSpace U (region p T)) := by
  change r U p T ≤ _ ∧ _ ≤ s U p T
  induction T using Finset.induction_on with
  | empty => simp [projectionRank, sectionRank, (zero U p).1]
  | @insert c T hc ih =>
    obtain ⟨a,b⟩ := insert_rank U p hc
    obtain ⟨u,v⟩ := insert_sum U p hc
    rw [u, v]
    exact ⟨a.trans (Nat.add_le_add_left ih.1 _), (Nat.add_le_add_left ih.2 _).trans b⟩

theorem freeRanks :
    open Matrix Function in
    ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C),
      (∀ c ∈ T, cutOrder B (fiber p c) = 1) → Free B p T →
        finrank (ZMod 2) (project B (region p T)) = projectionRank B p T ∧
        finrank (ZMod 2) (sectionSpace B (region p T)) = sectionRank B p T := by
  intro ι C _ U p T one free
  have total : T.card + sectionRank U p T = projectionRank U p T := by
    have h := sum_congr (s₁ := T) rfl fun c hc ↦
      (cutOrder_add_finrank_sectionSpace U (fiber p c))
    rw [sum_add_distrib, sum_congr rfl one] at h
    simpa [projectionRank, sectionRank] using h
  have eq := cutOrder_add_finrank_sectionSpace U (region p T)
  rw [show cutOrder U (region p T) = T.card from free] at eq
  obtain ⟨a,b⟩ := rank_bounds U p T
  omega

namespace Selection

/-- A failed extension by one boundary bit forces a loss on at least one side. -/
theorem obstruction {Y : Finset C} {c : C} (one : cutOrder U (fiber p c) = 1)
    (free : Free U p Y) (hc : c ∉ Y) (fail : ¬ Free U p (insert c Y)) :
    r U p (insert c Y) ≤ r U p Y + s U p {c} ∨
    s U p Y + r U p {c} ≤ s U p (insert c Y) := by
  have singleRank := rank U p {c}
  rw [single, one] at singleRank
  have base := rank U p Y
  have extended := rank U p (insert c Y)
  obtain ⟨a,b⟩ := insert_rank U p hc
  unfold Free at free fail
  rw [card_insert_of_notMem hc] at fail
  omega

theorem marginal (Y : Finset C) {c : C} {T : Finset C} (hc : c ∉ T) :
    r U p (Y ∪ insert c T) + r U p Y ≤ r U p (Y ∪ T) + r U p (insert c Y) ∧
    s U p (Y ∪ T) + s U p (insert c Y) ≤ s U p (Y ∪ insert c T) + s U p Y := by
  have h := sub_super U p (Y ∪ T) (insert c Y)
  have hu : (Y ∪ T) ∪ insert c Y = Y ∪ insert c T := by ext; simp
  have hi : (Y ∪ T) ∩ insert c Y = Y := by ext; simp; grind
  rw [hu, hi] at h
  exact h

theorem sum_projection (Y H : Finset C)
    (low : ∀ c ∈ H, r U p (insert c Y) ≤ r U p Y + s U p {c}) :
    r U p (Y ∪ H) ≤ r U p Y + sectionRank U p H := by
  induction H using Finset.induction_on with
  | empty => simp [sectionRank]
  | @insert c H hc ih =>
    have := ih fun j hj ↦ low j (mem_insert_of_mem hj)
    have := low c (mem_insert_self ..)
    have := (marginal U p Y hc).1
    rw [(insert_sum U p hc).2]
    omega

theorem sum_section (Y D : Finset C)
    (high : ∀ c ∈ D, s U p Y + r U p {c} ≤ s U p (insert c Y)) :
    s U p Y + projectionRank U p D ≤ s U p (Y ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp [projectionRank]
  | @insert c D hc ih =>
    have := ih fun j hj ↦ high j (mem_insert_of_mem hj)
    have := high c (mem_insert_self ..)
    have := (marginal U p Y hc).2
    rw [(insert_sum U p hc).1]
    omega

/-- The section on Y survives as independent dimensions beyond H. -/
theorem disjoint_rank {Y H : Finset C} (dis : Disjoint Y H) :
    r U p H + s U p Y ≤ r U p (Y ∪ H) := by
  have hu : region p (Y ∪ H) ∪ (region p Y)ᶜ = Set.univ := by
    ext; simp [region]; tauto
  have hi : region p (Y ∪ H) ∩ (region p Y)ᶜ = region p H := by
    ext i
    have : p i ∈ Y → p i ∈ H → False := fun hy hh ↦ disjoint_left.mp dis hy hh
    simp [region]; tauto
  have h := finrank_project_submodular U (region p (Y ∪ H)) (region p Y)ᶜ
  change proj U _ + proj U _ ≤ r U p (Y ∪ H) + proj U _ at h
  rw [hu, hi] at h
  have eq : proj U Set.univ = finrank (ZMod 2) U := by
    have a := finrank_sectionSpace_add_finrank_project U (region p (∅ : Finset C))
    change s U p ∅ + proj U _ = _ at a
    simpa [region, (zero U p).2] using a
  have eq' : s U p Y + proj U (region p Y)ᶜ = finrank (ZMod 2) U :=
    finrank_sectionSpace_add_finrank_project U _
  rw [eq, ← eq'] at h
  unfold r at h ⊢
  omega

end Selection

theorem select :
    open Matrix Function in
    ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C), (∀ c ∈ T, cutOrder B (fiber p c) = 1) →
      ∃ Y H L : Finset C, Y ⊆ T ∧ Free B p Y ∧ Disjoint H L ∧ H ∪ L = T ∧ Sides B p H L Y.card := by
  intro ι C _ U p T one
  let family := T.powerset.filter (Free U p)
  have ne : family.Nonempty := ⟨∅, by simp [family, Free, region]⟩
  obtain ⟨Y,hy,best⟩ := family.exists_max_image card ne
  obtain ⟨ys,free⟩ := mem_filter.mp hy
  have sub : Y ⊆ T := mem_powerset.mp ys
  let low (c : C) := r U p (insert c Y) ≤ r U p Y + s U p {c}
  let H := (T \ Y).filter low
  let D := (T \ Y) \ H
  have dis : Disjoint Y H := by
    exact disjoint_left.mpr fun _ hy hh ↦ (mem_sdiff.mp (mem_filter.mp hh).1).2 hy
  have yd : Disjoint Y D := by
    exact disjoint_left.mpr fun _ hy hd ↦ (mem_sdiff.mp (mem_sdiff.mp hd).1).2 hy
  have hd : Disjoint H D := by
    exact disjoint_left.mpr fun _ hh hd ↦ (mem_sdiff.mp hd).2 hh
  have cover : H ∪ (Y ∪ D) = T := by
    ext c
    have : c ∈ Y → c ∈ T := fun h ↦ sub h
    simp only [D, H, mem_union, mem_sdiff, mem_filter]
    tauto
  refine ⟨Y,H,Y ∪ D,sub,free,disjoint_union_right.mpr ⟨dis.symm,hd⟩,cover,?_⟩
  have base := rank U p Y
  rw [show cutOrder U (region p Y) = Y.card from free] at base
  constructor
  · change r U p H ≤ _
    have := sum_projection U p Y H fun _ hc ↦ (mem_filter.mp hc).2
    have := disjoint_rank U p dis
    omega
  · change _ ≤ s U p (Y ∪ D) + Y.card
    have high (c : C) (hc : c ∈ D) : s U p Y + r U p {c} ≤ s U p (insert c Y) := by
      obtain ⟨out,nh⟩ := mem_sdiff.mp hc
      obtain ⟨ct,cy⟩ := mem_sdiff.mp out
      have fail : ¬ Free U p (insert c Y) := by
        intro more
        have h := best (insert c Y) (mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset ct sub),more⟩)
        rw [card_insert_of_notMem cy] at h
        omega
      exact (obstruction U p (one c ct) free cy fail).resolve_left fun a ↦
        nh (mem_filter.mpr ⟨out,a⟩)
    have eq : r U p Y = projectionRank U p Y :=
      (freeRanks U p Y (fun c hc ↦ one c (sub hc)) free).1
    have add : projectionRank U p (Y ∪ D) = projectionRank U p Y + projectionRank U p D :=
      sum_union yd
    have := sum_section U p Y D high
    omega

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # A quantitative bound on simultaneous bad order-one blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem freeBound :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C), Free B p T → (∀ c ∈ T, Bad B (fiber p c)) →
        T.card ≤ 2 ^ (Flag.nonregularity B + 1) := by
  intro ι C _ _ U p T hfree hbad
  choose f hb hn using fun c : ↥T ↦ (hbad c c.property).2
  obtain ⟨I,E,h⟩ := buildTable U p T f hfree hb
  by_contra! many
  obtain ⟨a,b,r,hs⟩ := staircase (Flag.nonregularity U + 2) E h.inj
    (by rw [Fintype.card_coe]; exact many)
  have := tableBound U p T f I E _ a b r h hs hb hn
  omega

theorem detach :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (T : Finset C), (∀ c ∈ T, Bad B (fiber p c) ∧ Flag.Small B (fiber p c)) →
      ∃ H L : Finset C, ∃ V, Disjoint H L ∧ H ∪ L = T ∧ Replaced B p H L V ∧
        distance B V ≤ 2 * 2 ^ (Flag.nonregularity B + 1) ∧
        regularDistance V ≤ regularDistance (project B (region p T)ᶜ) := by
  intro ι C _ _ U p T h
  obtain ⟨Y,H,L,hy,hf,hd,rfl,hc⟩ := select U p T (fun c hm ↦ (h c hm).1.1)
  have hq := freeBound U p Y hf (fun c hm ↦ (h c (hy hm)).1)
  obtain ⟨V,hv,he,hb⟩ := replace_eq U p H L Y.card hd hc
    (fun c hm ↦ (h c (mem_union.mpr (Or.inl hm))).2.2)
    (fun c hm ↦ (h c (mem_union.mpr (Or.inr hm))).2.1)
  exact ⟨H,L,V,hd,rfl,hv,he.trans (Nat.mul_le_mul_left _ hq),hb⟩

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # One good block is one expansion

Read the new block on the left and all other coordinates on the right.
A zero-order block is independent. At order one, equality with the
surviving label on the right is precisely the test for splicing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

open Binary Replication
open scoped Classical

variable {ι : Type} [Fintype ι] {B C : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι}

private theorem independent (hp : Private B D I) (dis : Disjoint D K)
    (reg : Regular (project B D)) (zero : cutOrder B D = 0)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  let select : ι → D ⊕ ι := fun i ↦ if hi : i ∈ D then .inl ⟨i,hi⟩ else .inr i
  suffices eq : center B K = copies (directSum (project B D) (center B (K ∪ (D ∩ I)))) select by
    rw [eq]
    exact (prev.independent reg).read select
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,out,_⟩ := prepare hp dis hx
    refine mem_copies.mpr ⟨Sum.elim (restrictCoords (ZMod 2) D x) y,
      mem_directSum.mpr ⟨mem_project.mpr ⟨x,hx.1,rfl⟩,hy⟩,?_⟩
    funext i
    by_cases hi : i ∈ D
    · simp [select,hi]
    simpa [select,hi] using out i hi
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hx
  obtain ⟨left,right⟩ := mem_directSum.mp hz
  obtain ⟨a,ha,eq⟩ := mem_project.mp left
  refine splice (x := a) dis right ?_ ?_ ?_
  · rw [(cutOrder_eq_zero_iff B D).mp zero]
    exact mem_project.mpr ⟨_,B.sub_mem ha right.1,rfl⟩
  · intro i hi
    simpa [select,hi] using (congrFun eq ⟨i,hi⟩).symm
  intro i hi
  simp [select,hi]

private theorem edge (hp : Private B D I) (dis : Disjoint D K)
    (good : Good B D) (one : cutOrder B D = 1)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  obtain ⟨f,bit⟩ := bitExists B D one
  have reg : Regular (B.map (label D f)) :=
    by_contra fun bad ↦ good.2.2 ⟨one,f,bit,bad⟩
  obtain ⟨j,_,mark⟩ := marker hp one bit
  have value (y) (hy : y ∈ center B (K ∪ (D ∩ I))) : f y = y j :=
    mark y hy.1 fun i hi ↦ congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,Or.inr hi⟩
  let select : ι → (D ⊕ Unit) ⊕ ι :=
    fun i ↦ if hi : i ∈ D then .inl (.inl ⟨i,hi⟩) else .inr i
  suffices eq : center B K = copies
      (matching (B.map (label D f)) (center B (K ∪ (D ∩ I)))
        (fun _ : Unit ↦ Sum.inr ()) (fun _ ↦ j)) select by
    rw [eq]
    exact (prev.edge reg (nonloop one bit) j).read select
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,out,diff⟩ := prepare hp dis hx
    have same := (bit _ (B.sub_mem hx.1 hy.1)).mpr diff
    rw [map_sub,sub_eq_zero] at same
    refine mem_copies.mpr ⟨Sum.elim (label D f x) y,
      mem_matching_elim.mpr ⟨⟨x,hx.1,rfl⟩,hy,fun _ ↦ same.trans (value y hy)⟩,?_⟩
    funext i
    by_cases hi : i ∈ D
    · simp [select,hi,label]
    simpa [select,hi] using out i hi
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hx
  obtain ⟨leftRight,matchJ⟩ := mem_matching.mp hz
  obtain ⟨⟨a,ha,eq⟩,right⟩ := mem_directSum.mp leftRight
  refine splice (x := a) dis right ?_ ?_ ?_
  · apply (bit _ (B.sub_mem ha right.1)).mp
    rw [map_sub,sub_eq_zero,value _ right]
    exact (congrFun eq (.inr ())).trans (matchJ ())
  · intro i hi
    simpa [select,hi,label] using (congrFun eq (.inl ⟨i,hi⟩)).symm
  intro i hi
  simp [select,hi]

theorem step (hp : Private B D I) (dis : Disjoint D K) (good : Good B D)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  rcases good.1.eq_or_lt with one | zero
  · exact edge hp dis good one prev
  exact independent hp dis good.2.1 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zero)) prev

end GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

/-! # A single expansion for all good blocks

Release the private slots in each selected block. The remaining pins can
be cleared without changing any selected entry. Reading just those
entries, with a regular zero coordinate for padding, completes the
expansion.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Replication
open scoped Classical

namespace GoodExpansion

variable {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I : Set ι}

omit [Fintype C] in
theorem release (hp : Pivots B p I) (G : Finset C) (good : ∀ c ∈ G, Good B (fiber p c)) :
    Expansion (center B I) (center B (I \ region p G)) := by
  induction G using Finset.induction_on with
  | empty =>
    have eq : I \ region p ∅ = I := by ext; simp [region]
    rw [eq]
    exact .refl
  | @insert c G ne ih =>
    have dis : Disjoint (fiber p c) (I \ region p (insert c G)) := by
      refine Set.disjoint_left.mpr fun i hi hi' ↦ hi'.2 ?_
      exact Finset.mem_insert.mpr (Or.inl hi)
    apply step (hp c) dis (good _ (Finset.mem_insert_self ..))
    have eq : (I \ region p (insert c G)) ∪ (fiber p c ∩ I) = I \ region p G := by
      ext i
      by_cases h : p i = c <;> simp [region,fiber,h,ne]
    rw [eq]
    exact ih (fun i hi ↦ good i (Finset.mem_insert_of_mem hi))

theorem read_region (hp : Pivots B p I) (G : Finset C) (good : ∀ c ∈ G, Good B (fiber p c)) :
    Expansion (center B I) (project B (region p G)) := by
  let S := region p G
  have whole : Whole p Sᶜ := by
    intro i j eq
    change p i ∉ G → p j ∉ G
    rw [eq]
    exact id
  have eq : project B S = project (center B (I \ S)) S := by
    refine le_antisymm ?_ (project_mono inf_le_left S)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,sub,pins⟩ := hp.clear_on whole x
    refine mem_project.mpr ⟨x - z,⟨B.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · exact funext fun i ↦ sub_eq_zero.mpr (pins i ⟨i.property.2,i.property.1⟩).symm
    have out (i : S) : z i = 0 := by_contra fun hn ↦ sub hn i.property
    exact funext fun i ↦ show x i - z i = x i by rw [out,sub_zero]
  change Expansion (center B I) (project B S)
  rw [eq]
  exact (release hp G good).read (Subtype.val : S → ι)

end GoodExpansion

theorem goodDistance :
    open Finset Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι) (G : Finset C), Pivots B p I →
      (∀ c ∈ G, Good B (fiber p c)) →
      regularDistance (project B (region p G)) ≤ 4 * regularDistance (center B I) := by
  intro ι C _ _ B p I G hp good
  exact (GoodExpansion.read_region hp G good).bound

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Order-one restoration with no assumption on the number of blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem quantitative :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι), Partition B (Flag.Small B) 1 p →
      Pivots B p I → regularDistance B ≤ 2 * 2 ^ (Flag.nonregularity B + 1) +
        4 * regularDistance (center B I) := by
  intro ι C _ _ U p I ds hp
  let T := univ.filter fun c ↦ Bad U (fiber p c)
  obtain ⟨H,L,V,_,_,_,hv,hv'⟩ := detach U p T
    (fun c hc ↦ ⟨(mem_filter.mp hc).2,(ds c).2⟩)
  have hgood : ∀ c ∈ Tᶜ, Good U (fiber p c) := by
    intro c hc
    exact ⟨(ds c).1,(ds c).2.1,fun he ↦ (mem_compl.mp hc)
      (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  have hδ := goodDistance U p I Tᶜ hp hgood
  have h : region p Tᶜ = (region p T)ᶜ := by ext i; simp [region]
  rw [h] at hδ
  exact (regularDistance_triangle U V).trans (Nat.add_le_add hv (hv'.trans hδ))

theorem restoreBlocks : RestoreBlocks := by
  intro k a
  refine ⟨2 * 2 ^ (k + 1) + 4 * a,?_⟩
  intro ι C _ _ U p I count ds hp hcenter
  exact (quantitative U p I ds hp).trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ count)))
    (Nat.mul_le_mul_left 4 hcenter))

theorem restoreOne : Flag.RestoreOne := orderOneReduction restoreBlocks

theorem internalReduction :
    Flag.RestoreTwo → Flag.InternalBound := Flag.restoration restoreOne

end GroupOptimization.DeltaModularIP.Shared.Block

end

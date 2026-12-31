import GeneralDeltaChallenges.Block
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.Sum.Distance
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Minors.Basic

/-! # Simplifying the center of a partition

Keep one original label for each nonzero coordinate functional. Recover
all live coordinates by copying and reinsert the zero coordinates as a
zero summand. Taking the section on the unpinned labels first exhibits
the simplified center as a minor up to a bijection.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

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

theorem simplify_eq : Simplify := by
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

end GroupOptimization.GeneralDeltaIP.Block

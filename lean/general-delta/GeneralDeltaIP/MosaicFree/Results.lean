import GeneralDeltaChallenges.MosaicExpand
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridTestShrink.Results

/-! # Keeping an independent pin set and one live mark per cell -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Relations Binary Function Grid Block
open scoped Classical

variable {E C I : Type} {U : Space E} {P : Set E} {p : E → C} {f : I → E}

private theorem retained (inj : Injective (p ∘ f)) (away : ∀ i, f i ∉ P) :
    HasMinor (project U (P ∪ Set.range f)) (pinRead U P f) := by
  let S := P ∪ Set.range f
  let a : I → S := fun i ↦ ⟨f i,.inr (Set.mem_range_self i)⟩
  apply (readMinor _ _).mpr
  refine ⟨Subtype.val ⁻¹' P,a,fun i j eq ↦ inj (congrArg (fun x : S ↦ p x.val) eq),
    away,?_⟩
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,zero,rfl⟩
    exact ⟨y,hy,fun i hi ↦ zero ⟨i,.inl hi⟩ hi,rfl⟩
  rintro ⟨y,hy,zero,rfl⟩
  exact ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,fun i hi ↦ zero i.val hi,rfl⟩

/-- Once the pins have their prescribed values, a pinned word changes
the unique mark in the cell without disturbing those values. -/
private theorem assign (inj : Injective (p ∘ f)) (live : Live (pinRead U P f))
    (full : project U P = ⊤) (c : C) (z : Bits E) :
    ∃ y ∈ U, Set.EqOn y z ((P ∪ Set.range f) ∩ fiber p c) := by
  obtain ⟨y,hy,eq⟩ := mem_project.mp
    (show restrictCoords (ZMod 2) P z ∈ project U P by rw [full]; exact Submodule.mem_top)
  have pins (e) (he : e ∈ P) : y e = z e := congrFun eq ⟨e,he⟩
  by_cases mark : ∃ i, p (f i) = c
  · obtain ⟨i,rfl⟩ := mark
    obtain ⟨w,hw,nz⟩ := live i
    obtain ⟨x,hx,zero,rfl⟩ := mem_pinRead.mp hw
    change x (f i) ≠ 0 at nz
    let b := (z (f i) - y (f i)) / x (f i)
    refine ⟨y + b • x,U.add_mem hy (U.smul_mem _ hx),?_⟩
    rintro e ⟨(he|⟨j,rfl⟩),hc⟩
    · simp [zero e he,pins e he]
    have same : j = i := inj hc
    subst j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show b * x (f i) = _ from
      div_mul_cancel₀ _ nz,add_sub_cancel]
  refine ⟨y,hy,?_⟩
  rintro e ⟨(he|⟨j,rfl⟩),hc⟩
  · exact pins e he
  exact (mark ⟨j,hc⟩).elim

theorem freeMarks : FreeMarks := by
  rintro E I C _ _ U X p live ⟨D,f,inj,away,eq⟩
  obtain ⟨P,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have full : project U P = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have same : pinRead U P f = X := by
    change Replication.copies (center U P) f = X
    rw [center_eq_of_rank sub span]
    exact eq
  rw [← same] at live ⊢
  let S := P ∪ Set.range f
  refine ⟨S,?_,retained inj (fun i hi ↦ away i (sub hi))⟩
  intro c
  let T := fiber (p ∘ (Subtype.val : S → E)) c
  let a : T → E := fun i ↦ i.val.val
  have mono : Injective a := Subtype.val_injective.comp Subtype.val_injective
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,hy,agree⟩ := assign inj live full c (extend a x 0)
  refine mem_project.mpr ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,?_⟩
  exact funext fun i ↦ (agree (show a i ∈ S ∩ fiber p c from
    ⟨i.val.property,i.property⟩)).trans (mono.extend_apply x 0 i)

end GroupOptimization.GeneralDeltaIP.Mosaic

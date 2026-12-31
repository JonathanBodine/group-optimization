import GeneralDeltaChallenges.QuotientDevice

/-! # Independent input pairs and the product of the physical projections -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Block
open scoped Classical

variable {E C : Type} {U : Space E} {t : E → C} {a : Slots t}

private theorem localCondition {w : Bits (E ⊕ C × Fin 2)} :
    w ∈ relation U t a ↔ ∀ c, (fun i : fiber t c ↦ w (.inl i.val)) -
        a c (fun j ↦ w (.inr (c,j))) ∈ sectionSpace U (fiber t c) := by
  rw [relation,Submodule.mem_iInf]
  rfl

theorem full : Full := by
  intro E C _ _ U t a
  constructor
  · intro S w hw
    let z := ((Sum.elim t (Prod.fst : C × Fin 2 → C)) ⁻¹' S).indicator w
    apply localCondition.mpr
    intro c
    have left : (fun i : fiber t c ↦ z (.inl i.val)) =
        if c ∈ S then (fun i : fiber t c ↦ w (.inl i.val)) else 0 := by
      funext i
      have eq : t i.val = c := i.property
      by_cases h : c ∈ S <;> simp [z,eq,h]
    have right : (fun j : Fin 2 ↦ z (.inr (c,j))) =
        if c ∈ S then (fun j : Fin 2 ↦ w (.inr (c,j))) else 0 := by
      funext j
      by_cases h : c ∈ S <;> simp [z,h]
    rw [left,right]
    split
    · exact localCondition.mp hw c
    simp
  · apply top_unique
    intro y _
    let x : Bits E := fun i ↦ a (t i) (fun j ↦ y (t i,j)) ⟨i,rfl⟩
    refine ⟨Sum.elim x y,localCondition.mpr ?_,rfl⟩
    intro c
    have eq : (fun i : fiber t c ↦ x i.val) = a c (fun j ↦ y (c,j)) := by
      funext i
      obtain ⟨i,hi⟩ := i
      change t i = c at hi
      subst c
      rfl
    change (fun i : fiber t c ↦ x i.val) - a c (fun j ↦ y (c,j)) ∈ _
    rw [eq,sub_self]
    exact Submodule.zero_mem _
  intro c
  have eq : (Prod.fst : C × Fin 2 → C) ⁻¹' {c} = Set.range (Prod.mk c : Fin 2 → C × Fin 2) := by
    ext ⟨i,j⟩
    simp [eq_comm]
  rw [eq]
  simpa using Set.ncard_image_le (s := Set.univ) (f := (Prod.mk c : Fin 2 → C × Fin 2))

theorem image : Image := by
  intro E C _ _ U t a presents
  ext x
  rw [product,Submodule.mem_iInf]
  constructor
  · rintro ⟨w,hw,rfl⟩ c
    exact (presents c _).mpr ⟨_,localCondition.mp hw c⟩
  intro hx
  choose b hb using fun c ↦ (presents c _).mp (hx c)
  exact ⟨Sum.elim x (fun p ↦ b p.1 p.2),localCondition.mpr hb,rfl⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice

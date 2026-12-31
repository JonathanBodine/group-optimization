import GeneralDeltaIP.BlockTable.Indicators

/-! # A free family has an injective exterior reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Table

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

end GroupOptimization.GeneralDeltaIP.Block.Table

import GeneralDeltaIP.CellMinor.Merge

/-! # Descending a public map through coordinate projection

Once discarded private words have zero public image, any linear lift
of the projected domain gives the same readings. For the cell bound
we may therefore use a lift supported on the requested cell.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair.CellMinor

open Function Binary
open scoped Classical

variable {ι V C : Type} {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {S : Set ι}
    {g : (S → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem factor (kill : ∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → f x = 0) :
    ∃ g : (S → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2),
      ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x := by
  let r := (restrictCoords (ZMod 2) S).comp A.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨f.comp (A.subtype.comp q),?_⟩
  intro x hx
  let a : A := ⟨x,hx⟩
  have right : r (q (r a)) = r a := by
    have eq : q (r a) = p (r.rangeRestrict a) := DFunLike.congr_fun hq (r.rangeRestrict a)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have hz := kill ((q (r a)).val - x) (A.sub_mem (q (r a)).property hx)
    (by rw [map_sub]; exact sub_eq_zero.mpr right)
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem factor_project (he : ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x) :
    project (A ⊓ LinearMap.ker f) S = project A S ⊓ LinearMap.ker g := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
      ((he x hx).trans (LinearMap.mem_ker.mp hk))⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
    ((he x hx).symm.trans (LinearMap.mem_ker.mp hk))⟩,rfl⟩

private theorem restrict_indicator (tag : ι → C) (T : Set C) (S : Set ι) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) S ((tag ⁻¹' T).indicator x) =
      ((tag ∘ Subtype.val) ⁻¹' T).indicator (restrictCoords (ZMod 2) S x) := by
  funext i
  exact (Set.indicator_comp_right (s := tag ⁻¹' T) (g := x) (Subtype.val : S → ι)).symm

theorem cells_factor [Fintype V] (h : Cells A tag f)
    (he : ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x) :
    Cells (project A S) (tag ∘ Subtype.val) g := by
  refine ⟨?_,?_,?_⟩
  · rintro T _ ⟨x,hx,rfl⟩
    exact mem_project.mpr ⟨_,h.1 T x hx,restrict_indicator tag T S x⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he x hx]
    exact h.2.1 x hx
  intro c
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  refine ⟨W,hw,?_⟩
  rintro _ ⟨x,hx,rfl⟩ hs
  have proj : restrictCoords (ZMod 2) S ((tag ⁻¹' {c}).indicator x) =
      restrictCoords (ZMod 2) S x := by
    rw [restrict_indicator]
    funext i
    by_cases hi : i ∈ (tag ∘ Subtype.val) ⁻¹' ({c} : Set C)
    · exact Set.indicator_of_mem hi _
    exact (Set.indicator_of_notMem hi _).trans (by_contra fun hn ↦ hi (hs (Ne.symm hn)))
  rw [← proj,he _ (h.1 {c} x hx)]
  exact sub _ (h.1 {c} x hx) fun _ hi ↦ by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)

end GroupOptimization.GeneralDeltaIP.Pair.CellMinor

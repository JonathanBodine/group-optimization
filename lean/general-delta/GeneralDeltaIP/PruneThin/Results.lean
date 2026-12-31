import GeneralDeltaChallenges.PrunePattern
import GeneralDeltaIP.PrunePivot.Results
import GeneralDeltaIP.GridRead.Results

/-! # Lifting a thinned projection through a minor -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Binary Relations Function Grid
open scoped Classical

variable {E M I : Type} {U : Space E} {P D : Set E} {f : M → E}

/-- Retain a basis of the pins and just the selected positions. Pinning
the basis on this projection gives the desired projected minor. -/
theorem Thin.retain (U : Space E) (inj : Injective f) (off : ∀ i, f i ∉ P)
    (sub : D ⊆ P) (det : ∀ y ∈ U, Set.EqOn y 0 D → Set.EqOn y 0 P) (T : Set M) :
    HasMinor (project U (D ∪ f '' T)) (project (pinRead U P f) T) := by
  let S := D ∪ f '' T
  let g : T → S := fun i ↦ ⟨f i,.inr ⟨_,i.property,rfl⟩⟩
  have gi : Injective g := fun _ _ eq ↦ Subtype.ext (inj (congrArg Subtype.val eq))
  refine (readMinor _ _).mpr ⟨Subtype.val ⁻¹' D,g,gi,fun i h ↦ off i (sub h),?_⟩
  ext z
  rw [mem_pinRead,mem_project]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    have onD : Set.EqOn x 0 D := fun i hi ↦ zero ⟨i,.inl hi⟩ hi
    exact ⟨x ∘ f,mem_pinRead.mpr ⟨x,hx,fun _ hi ↦ det _ hx onD hi,rfl⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,zero,rfl⟩ := mem_pinRead.mp hy
  exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,fun i hi ↦ zero _ (sub hi),rfl⟩

theorem thinMinor : ThinMinor := by
  intro E M I _ _ _ U V X minor thin z
  obtain ⟨P,f,inj,off,rfl⟩ := (readMinor _ _).mp minor
  obtain ⟨D,sub,identify,det⟩ := Pivots.coordinates U P
  obtain ⟨x,hx,matchD⟩ := identify z
  obtain ⟨T,⟨y,hy,matchT⟩,keep⟩ := thin ((z-x) ∘ f)
  obtain ⟨w,hw,zero,rfl⟩ := mem_pinRead.mp hy
  refine ⟨D ∪ f '' T,⟨w+x,U.add_mem hw hx,?_⟩,
    (Thin.retain U inj off sub det T).trans keep⟩
  rintro i (hi | ⟨j,hj,rfl⟩)
  · rw [Pi.add_apply,zero i (sub hi),zero_add,matchD hi]
  exact eq_sub_iff_add_eq.mp (show w (f j) = z (f j) - x (f j) from matchT hj)

theorem thinInside : ThinInside := by
  intro E M I _ _ _ U V X S minor thin z
  obtain ⟨T,⟨y,hy,eq⟩,keep⟩ := thinMinor _ _ _ minor thin (z ∘ Subtype.val)
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
  let g : T → ↥(Subtype.val '' T) := fun i ↦ ⟨i.val.val,⟨i.val,i.property,rfl⟩⟩
  have gi : Injective g := by
    intro i j h
    have he : i.val.val = j.val.val := congrArg (fun k : ↥(Subtype.val '' T) ↦ k.val) h
    exact Subtype.ext (Subtype.ext he)
  refine ⟨Subtype.val '' T,fun _ ⟨i,_,he⟩ ↦ he ▸ i.property,⟨x,hx,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact eq hi
  have same : Replication.copies (project U (Subtype.val '' T)) g =
      project (project U S) T := by
    rw [Replication.copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  exact ((Minor.refl.has.read_inj gi).trans (same.symm ▸ keep))

end GroupOptimization.GeneralDeltaIP.Prune

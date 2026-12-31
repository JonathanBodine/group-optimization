import GeneralDeltaChallenges.GridBoundary
import GeneralDeltaIP.GridTransfer.Minor

/-! # A single pin set and a coordinate injection describe any minor

A projection restricts the injection. A section also adds the images
of the discarded labels to the pin set. Conversely the pins are imposed
by one section before reading the surviving coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Function Replication

variable {K X I : Type} [Field K] {U : Submodule K (X → K)}
    {V : Submodule K (I → K)} {P : Set X} {f : I → X}

theorem mem_pinRead {x : I → K} : x ∈ pinRead U P f ↔
    ∃ y ∈ U, (∀ i ∈ P, y i = 0) ∧ y ∘ f = x := by
  constructor
  · rintro ⟨y,⟨hy,zero⟩,eq⟩
    exact ⟨y,hy,fun i hi ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨i,hi⟩,eq⟩
  rintro ⟨y,hy,zero,eq⟩
  exact ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ zero i i.property)⟩,eq⟩

private theorem section_read (U : Submodule K (X → K)) (P : Set X) (f : I → X) (S : Set I) :
    pinRead U (P ∪ f '' Sᶜ) (f ∘ (Subtype.val : S → I)) = sectionSpace (pinRead U P f) S := by
  ext x
  rw [mem_pinRead,mem_sectionSpace]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    refine ⟨y ∘ f,mem_pinRead.mpr ⟨y,hy,fun i hi ↦ zero i (.inl hi),rfl⟩,?_,rfl⟩
    exact funext fun i ↦ zero (f i) (.inr ⟨i,i.property,rfl⟩)
  rintro ⟨z,hz,zero,rfl⟩
  obtain ⟨y,hy,pin,rfl⟩ := mem_pinRead.mp hz
  refine ⟨y,hy,?_,rfl⟩
  rintro i (hi|⟨j,hj,rfl⟩)
  · exact pin i hi
  exact congrFun zero ⟨j,hj⟩

private theorem minor_read (m : Minor U V) :
    ∃ (P : Set X) (f : I → X), Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = V := by
  induction m with
  | refl =>
    refine ⟨∅,id,injective_id,fun _ ↦ Set.notMem_empty _,?_⟩
    ext x
    simp [mem_pinRead]
  | project _ S ih =>
    obtain ⟨P,f,inj,off,rfl⟩ := ih
    refine ⟨P,f ∘ Subtype.val,inj.comp Subtype.val_injective,fun i ↦ off i,?_⟩
    rw [pinRead,pinRead,project,copies,copies,← Submodule.map_comp]
    rfl
  | sectionSpace _ S ih =>
    obtain ⟨P,f,inj,off,rfl⟩ := ih
    refine ⟨P ∪ f '' Sᶜ,f ∘ Subtype.val,inj.comp Subtype.val_injective,?_,section_read ..⟩
    rintro i (hit|⟨j,hj,same⟩)
    · exact off i hit
    exact hj ((inj same).symm ▸ i.property)

theorem readMinor : ReadMinor := by
  intro K X I _ U V
  constructor
  · rintro ⟨J,W,m,e,rfl⟩
    obtain ⟨P,f,inj,off,rfl⟩ := minor_read m
    exact ⟨P,f ∘ e,inj.comp e.injective,fun i ↦ off (e i),(copies_comp _ f e).symm⟩
  rintro ⟨P,f,inj,off,rfl⟩
  let g : I → ↥(Pᶜ : Set X) := fun i ↦ ⟨f i,off i⟩
  have mono : Injective g := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  have eq : copies (sectionSpace U Pᶜ) g = pinRead U P f := by
    rw [sectionSpace,compl_compl,project,copies,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (Minor.refl.has.sectionSpace Pᶜ).read_inj mono

end GroupOptimization.GeneralDeltaIP.Grid

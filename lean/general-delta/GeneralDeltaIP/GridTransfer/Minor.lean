import GeneralDeltaChallenges.GridRobust
import GeneralDeltaIP.Minors.Basic
import GeneralDeltaIP.Replication.Read

/-! # Composition for coordinate minors up to a final relabelling -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Finset Matrix Module Binary Function Replication
open scoped Classical

variable {K E F G : Type} [Field K] {U V : Submodule K (E → K)}
    {X : Submodule K (F → K)} {Y : Submodule K (G → K)}

theorem Minor.has (h : Minor U X) : HasMinor U X :=
  ⟨F,X,h,Equiv.refl F,copies_id _⟩

theorem HasMinor.relabel (h : HasMinor U X) (e : G ≃ F) : HasMinor U (copies X e) := by
  obtain ⟨I,W,m,f,rfl⟩ := h
  exact ⟨I,W,m,e.trans f,(copies_comp W f e).symm⟩

theorem HasMinor.project (h : HasMinor U X) (S : Set F) :
    HasMinor U (Binary.project X S) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let f : S ≃ ↥(e '' S) := e.subtypeEquiv (fun i ↦ (e.injective.mem_set_image).symm)
  refine ⟨_,_,m.project (e '' S),f,?_⟩
  rw [copies,Binary.project,Binary.project,copies,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem HasMinor.sectionSpace (h : HasMinor U X) (S : Set F) :
    HasMinor U (Binary.sectionSpace X S) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let f : S ≃ ↥(e '' S) := e.subtypeEquiv (fun i ↦ (e.injective.mem_set_image).symm)
  refine ⟨_,_,m.sectionSpace (e '' S),f,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_copies.mp hx
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    refine mem_sectionSpace.mpr ⟨_,mem_copies.mpr ⟨z,hz,rfl⟩,?_,rfl⟩
    funext i
    exact congrFun zero ⟨e i,fun hi ↦ i.2 (e.injective.mem_set_image.mp hi)⟩
  intro hx
  obtain ⟨y,hy,zero,rfl⟩ := mem_sectionSpace.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hy
  refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩,rfl⟩
  funext i
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun zero ⟨j,fun hj ↦ hi ⟨j,hj,rfl⟩⟩

theorem HasMinor.next (h : HasMinor U X) (g : Minor X Y) : HasMinor U Y := by
  induction g with
  | refl => exact h
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem HasMinor.trans (h : HasMinor U X) (g : HasMinor X Y) : HasMinor U Y := by
  obtain ⟨I,W,m,e,rfl⟩ := g
  exact (h.next m).relabel e

theorem HasMinor.read_inj (h : HasMinor U X) {f : G → F} (hf : Injective f) :
    HasMinor U (copies X f) := by
  let e := Equiv.ofInjective f hf
  have eq : copies (Binary.project X (Set.range f)) e = copies X f := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  exact eq ▸ (h.project (Set.range f)).relabel e

end GroupOptimization.GeneralDeltaIP

import GeneralDeltaChallenges.SceneryDivide
import GeneralDeltaIP.RepairQuotient.Results

/-! # Recombining the two views of a scene along their common boundary -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations PairRepair
open scoped Classical

theorem boundaryValues : BoundaryValues := by
  intro E V G x y h
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact G.outside (x-y) 0 (fun i hi ↦ sub_eq_zero.mpr (h i hi))

variable {E V M : Type} {G : Scene E V} {S : Set E} {p : M → V} {D : Set V}

private theorem read_shore (spec : ViewSpec) {u : Bits (E ⊕ M)} (hu : u ∈ shore G S p) :
    ∃ y z, z ∈ G.hidden ∧ wave G (G.graph \ S) y z = phys E M u ∧
      y ∘ p = marks E M u := by
  apply (spec G (G.graph \ S) id p (phys E M u) (marks E M u)).mp
  have eq : Sum.elim (phys E M u) (marks E M u) = u := by
    funext i
    cases i <;> rfl
  rwa [eq]

private theorem wave_add (d : Divide G S p D) (x y t : Bits V) (z : Bits E)
    (hz : z ∈ G.hidden) (inside : ∀ v ∉ D, t v = x v)
    (outside : ∀ v ∈ D ∪ Set.range p, t v = y v) :
    wave G G.graph t z = phys E M (edgeRead G.a G.b p S x) + wave G (G.graph \ S) y z := by
  funext e
  change wave G G.graph t z e =
    edgeRead G.a G.b p S x (.inl e) + wave G (G.graph \ S) y z e
  by_cases hs : e ∈ S
  · have hg := d.edges hs
    obtain ⟨a,b⟩ := d.inner e hs
    simp [wave,edgeRead,hs,hg,inside _ a,inside _ b,G.quiet y e hg,G.privateZero z hz e hg]
  by_cases hg : e ∈ G.graph
  · obtain ⟨a,b⟩ := d.outer e ⟨hg,hs⟩
    simp [wave,edgeRead,hs,hg,outside _ a,outside _ b]
  have eq := boundaryValues G t y (fun v hv ↦ outside v (d.border hv))
  simp [wave,edgeRead,hs,hg,eq]

theorem splitOf (viewSpec : ViewSpec) (totalSpec : TotalSpec) (viewInputs : ViewInputs) :
    Split := by
  intro E V M G S p D d
  obtain ⟨shift,free⟩ := viewInputs G (G.graph \ S) id p
  refine ⟨?_,shift,free d.roots,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ e hit he
    obtain ⟨y,z,hz,eq,_⟩ := read_shore (G := G) (S := S) (p := p) viewSpec hu
    apply hit
    rw [← eq]
    simp [wave,he,G.quiet y e (d.edges he),G.privateZero z hz e (d.edges he)]
  ext u
  rw [totalSpec,matchSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    refine ⟨edgeRead G.a G.b p S x,⟨x,rfl⟩,
      Sum.elim (wave G (G.graph \ S) x z) (x ∘ p),?_,rfl,?_⟩
    · exact (viewSpec G (G.graph \ S) id p _ _).mpr ⟨x,z,hz,rfl,rfl⟩
    exact wave_add d x x x z hz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rintro ⟨_,⟨x,rfl⟩,u,hu,agree,rfl⟩
  obtain ⟨y,z,hz,eq,root⟩ := read_shore viewSpec hu
  let t : Bits V := fun v ↦ if v ∈ D then y v else x v
  refine ⟨t,z,hz,?_⟩
  rw [← eq]
  apply wave_add d x y t z hz
  · exact fun v hv ↦ ite_eq_right hv
  rintro v (hv | ⟨i,rfl⟩)
  · exact ite_eq_left hv
  exact (ite_eq_right (d.miss i)).trans (congrFun (agree.trans root.symm) i)

end GroupOptimization.GeneralDeltaIP.Scenery

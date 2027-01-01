import GeneralDeltaChallenges.AstraWalksOrbits
import GeneralDeltaIP.AstraWalks.Marks
import GeneralDeltaIP.AstraWalks.Segments
import GeneralDeltaIP.FlowEquality.Region

/-! # Physical orbits of strongly connected components -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


theorem refl (f : I → Dart V) (x : State V) : Communicate f ∅ x x :=
  ⟨⟨notMem_empty _,.refl⟩,⟨notMem_empty _,.refl⟩⟩

theorem step (a : (directed f).Adj x y) : Route f ∅ x y :=
  ⟨notMem_empty _,.single ⟨a,notMem_empty _⟩⟩

theorem reflect (r : Route f ∅ x y) : Route f ∅ (mate y) (mate x) := by
  obtain ⟨_,r⟩ := r
  induction r with
  | refl => exact (refl _ _).1
  | tail _ e ih =>
    obtain ⟨⟨i,g⟩,_⟩ := e
    exact (step ⟨i,Trails.backwards g⟩).trans ih

theorem mates (r : Communicate f ∅ x y) : Communicate f ∅ (mate x) (mate y) :=
  ⟨reflect r.2,reflect r.1⟩

theorem of_arc (g : (f i).Goes x y) (h : Communicate f ∅ x y) : internal f i := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  simpa [mate_twice,internal] using mates h.symm

theorem arc_of (g : (f i).Goes x y) (h : internal f i) : Communicate f ∅ x y := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact (mates h).symm

variable [Fintype V]

@[simp] theorem in_block : y ∈ block f x ↔ Communicate f ∅ x y := by
  simp only [block,mem_filter,mem_univ,true_and]

theorem own (f : I → Dart V) (x : State V) : x ∈ block f x := in_block.mpr (refl f x)

theorem same (h : Communicate f ∅ x y) : block f x = block f y := by
  ext z
  rw [in_block,in_block]
  exact ⟨h.symm.trans,h.trans⟩

theorem of_same (h : block f x = block f y) : Communicate f ∅ x y :=
  in_block.mp (h.symm ▸ own f y)

theorem of_different (h : block f x ≠ block f (mate x)) : Sheet (block f x) := by
  intro y hy hm
  exact h (same ((in_block.mp hm).trans (mates (in_block.mp hy)).symm))

theorem mate_block (f : I → Dart V) (x : State V) :
    block f (mate x) = (block f x).image mate := by
  ext y
  rw [mem_image]
  constructor
  · intro h
    exact ⟨mate y,in_block.mpr (by simpa [mate_twice] using mates (in_block.mp h)),mate_twice _⟩
  rintro ⟨z,h,rfl⟩
  exact in_block.mpr (mates (in_block.mp h))

theorem own_site (f : I → Dart V) (x : State V) : x.1 ∈ orbit f x :=
  mem_image_of_mem _ (own f x)

theorem member (f : I → Dart V) (x : State V) : orbit f x ∈ orbits f :=
  mem_image_of_mem _ (mem_univ _)

theorem reverse (f : I → Dart V) (x : State V) : orbit f (mate x) = orbit f x := by
  rw [orbit,orbit,mate_block,sites,image_image]
  rfl

theorem site_eq (h : y.1 ∈ orbit f x) : orbit f x = orbit f y := by
  obtain ⟨z,hz,eq⟩ := mem_image.mp h
  have e : orbit f x = orbit f z := congrArg sites (same (in_block.mp hz))
  rcases mate_cases eq with rfl|rfl
  · exact e
  exact e.trans (reverse f y)

theorem separated (h : O ∈ orbits f) (k : R ∈ orbits f) (ne : O ≠ R) : Disjoint O R := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,_,rfl⟩ := mem_image.mp k
  refine disjoint_left.mpr fun v hx hy ↦ ne ?_
  exact (site_eq (y := (v,true)) hx).trans (site_eq (y := (v,true)) hy).symm

theorem ends (m : O ∈ orbits f) (h : edges f O i) : Signs.Inside f O i := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact ⟨h.2, by rw [site_eq (y := (f i).tail) h.2]; exact mem_image_of_mem _ (in_block.mpr h.1)⟩

theorem refine_component (C : Component f X T) :
    ∃ x, T ⊆ block f x ∧ T.image mate ⊆ block f (mate x) := by
  obtain ⟨x,hx⟩ := C.strong.1
  have sub : T ⊆ block f x := fun y hy ↦
    in_block.mpr (withinSet C.strong (disjoint_empty_right _) hx hy)
  exact ⟨x,sub,by rw [mate_block]; exact image_mono _ sub⟩

open private Packing.Joins Packing.Joins.step Packing.Joins.refl from GeneralDeltaIP.LiveCore.Results

theorem path (h : Communicate f ∅ x y) :
    ∃ P : DirPath (directed f), P.start = x ∧ P.finish = y ∧ ∀ z ∈ P.verts, z ∈ block f x := by
  obtain ⟨⟨_,r⟩,back⟩ := h
  change Packing.Joins (directed f) (block f x) x y
  induction r with
  | refl => exact Packing.Joins.refl _ (own _ _)
  | tail r e ih =>
    exact Packing.Joins.step (ih ((step e.1).trans back)) e.1
      (in_block.mpr ⟨⟨notMem_empty _,r.tail e⟩,back⟩)

theorem cycleComm {γ : I → G} [AddCommGroup G] (C : SimpleCycle (gainLift f γ))
    (hx : x ∈ C.verts) (hy : y ∈ C.verts) : Communicate f ∅ x y :=
  withinSet (Equality.cycle_strong C) (disjoint_empty_right _) hx hy

open PackingTransversals WallAccess

theorem arcInternal (C : SimpleCycle (base f)) {e} (m : e ∈ C.arcs) : internal f e.1 :=
  of_arc (Equality.reading f (fun _ ↦ (0:ℤ)) e)
    (cycleComm C ((cycle_visit C).mp (tail_mem_verts _ m)) ((cycle_visit C).mp (head_mem_verts _ m)))

omit [Fintype V] in
theorem arcInside (C : SimpleCycle (base f)) {e} (m : e ∈ C.arcs) :
    Signs.Inside f (sites C.verts) e.1 := by
  have a := mem_image_of_mem Prod.fst ((cycle_visit C).mp (tail_mem_verts _ m))
  have b := mem_image_of_mem Prod.fst ((cycle_visit C).mp (head_mem_verts _ m))
  rcases e with ⟨i,t⟩
  cases t
  · exact ⟨b,a⟩
  exact ⟨a,b⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits

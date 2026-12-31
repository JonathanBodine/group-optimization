import GeneralDeltaChallenges.RailGrid
import GeneralDeltaIP.RailGridRungs.Results
import GeneralDeltaIP.RailGridSide.Results

/-! # Assembling the disjoint cables and extending their prescribed values -/

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Grid SquareTest

theorem drawOf (boundary : Boundary) : Draw := by
  intro F n p f dir g lines pins
  have surface := boundary lines pins
  obtain ⟨w,cables,off,apart⟩ := rungs lines
  have outside (i : Rail p) (j : Rung p) : Disjoint (tunnel f i) (w j) :=
    (off j).symm.mono_left (Set.image_subset_range _ _)
  refine ⟨Sum.elim (tunnel f) w,surface.nodes,?_,?_,?_,surface.apart,surface.off,?_,pins.sideEq⟩
  · rintro (i|j)
    · have ne : f (nose i false) ≠ f (nose i true) := by
        intro eq
        have same : nose i false = nose i true := surface.nodes (congrArg rimCell eq)
        have impossible := congrArg (fun t : Node p ↦ t.2.2.val) same
        simp [nose] at impossible
      exact sideLink ne (lines.sideEq _ _ _ _)
    · exact cables j
  · rintro (i|i) (j|j) ne
    · exact surface.rails i j (fun eq ↦ ne (congrArg Sum.inl eq))
    · exact outside i j
    · exact (outside j i).symm
    · exact apart i j (fun eq ↦ ne (congrArg Sum.inr eq))
  · rintro (i|i) j
    · exact surface.ends i j
    · exact fun mem ↦ Set.disjoint_left.mp (off i) mem ⟨f j,rfl⟩
  · rintro i (j|j)
    · exact surface.avoid i j
    · exact (off j).symm.mono_left (Set.image_subset_range _ _)

theorem fill : Fill := by
  intro F n p f g w draw y z u
  have pick (v : Vertex n) : ∃ a : ZMod 2,
      (∀ i, rimCell (f i) = v → a = y i) ∧
      (∀ i, v ∈ slotSet g i → a = z i) ∧
      (∀ i, v ∈ w i → a = u i) := by
    by_cases node : ∃ i, rimCell (f i) = v
    · obtain ⟨i,rfl⟩ := node
      exact ⟨y i,fun j eq ↦ congrArg y (draw.nodes eq.symm),
        fun j h ↦ (draw.off j i h).elim,fun j h ↦ (draw.clear j i h).elim⟩
    have notNode (a : ZMod 2) (i) (eq : rimCell (f i) = v) : a = y i :=
      (node ⟨i,eq⟩).elim
    by_cases slot : ∃ i, v ∈ slotSet g i
    · obtain ⟨i,hi⟩ := slot
      refine ⟨z i,notNode _,?_,fun j hj ↦ (Set.disjoint_left.mp (draw.avoid i j) hi hj).elim⟩
      intro j hj
      exact congrArg z (by_contra fun ne ↦ Set.disjoint_left.mp (draw.apart i j ne) hi hj)
    have notSlot (a : ZMod 2) (i) (h : v ∈ slotSet g i) : a = z i :=
      (slot ⟨i,h⟩).elim
    by_cases cable : ∃ i, v ∈ w i
    · obtain ⟨i,hi⟩ := cable
      refine ⟨u i,notNode _,notSlot _,?_⟩
      intro j hj
      exact congrArg u (by_contra fun ne ↦ Set.disjoint_left.mp (draw.openApart i j ne) hi hj)
    exact ⟨0,notNode _,notSlot _,fun i h ↦ (cable ⟨i,h⟩).elim⟩
  choose x spec using pick
  exact ⟨x,fun i ↦ (spec _).1 i rfl,fun i v ↦ (spec v).2.1 i,fun i v ↦ (spec v).2.2 i⟩

end GroupOptimization.GeneralDeltaIP.RailGrid

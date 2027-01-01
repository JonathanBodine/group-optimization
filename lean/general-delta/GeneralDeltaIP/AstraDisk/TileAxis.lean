import GeneralDeltaIP.AstraDisk.Interleave

/-! # Two transverse pairs of boundary indices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

structure Axis (s : Tile m) (i j k l : Squares m) (R T : Set (Squares m)) : Prop where
  first : i ∈ s.border
  second : j ∈ s.border
  third : k ∈ s.border
  fourth : l ∈ s.border
  insideL : ∃ u ∈ s.core, linked i u
  insideR : ∃ u ∈ s.core, linked j u
  outsideL : ∃ u ∈ s.cellsᶜ, linked k u
  outsideR : ∃ u ∈ s.cellsᶜ, linked l u
  cover : s.border ⊆ R ∪ T
  steps : ∀ i ∈ s.border, ∀ j ∈ s.border, linked i j →
    (i ∈ R ∧ j ∈ R) ∨ (i ∈ T ∧ j ∈ T)
  left : i ∉ T
  right : j ∉ R
  cut : R ∩ T ⊆ {k,l}
  distinct : i ≠ j ∧ k ≠ l
  dis : Disjoint (insert i (insert j s.core)) (insert k (insert l s.cellsᶜ))
  jump : ¬ linked k l

lemma Tile.axes (s : Tile m) : ∃ i j k l R T, Axis s i j k l R T := by
  have := s.width
  have := s.right
  have := s.high
  have := s.left
  have := s.low
  let i : Squares m := (⟨s.x,by omega⟩,⟨s.y+1,by omega⟩)
  let j : Squares m := (⟨s.x+s.size,by omega⟩,⟨s.y+1,by omega⟩)
  let k : Squares m := (⟨s.x+1,by omega⟩,⟨s.y,by omega⟩)
  let l : Squares m := (⟨s.x+1,by omega⟩,⟨s.y+s.size,by omega⟩)
  let R := {q ∈ s.border | q.1.val ≤ s.x+1}
  let T := {q ∈ s.border | s.x+1 ≤ q.1.val}
  refine ⟨i,j,k,l,R,T,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals try (simp only [i,j,k,l,Tile.border,Tile.cells,Tile.band,Tile.core,
    mem_sdiff,mem_ofPred_eq]; omega)
  · refine ⟨(⟨s.x+1,by omega⟩,⟨s.y+1,by omega⟩),?_,.inl (.inl ⟨rfl,rfl⟩)⟩
    simp only [Tile.core,mem_ofPred_eq]; omega
  · refine ⟨(⟨s.x+s.size-1,by omega⟩,⟨s.y+1,by omega⟩),?_,.inr (.inl ⟨?_,rfl⟩)⟩
    · simp only [Tile.core,mem_ofPred_eq]; omega
    simp only [j]; omega
  · refine ⟨(⟨s.x+1,by omega⟩,⟨s.y-1,by omega⟩),?_,.inr (.inr ⟨rfl,?_⟩)⟩
    · simp only [Tile.cells,Tile.band,mem_compl_iff,mem_ofPred_eq]; omega
    simp only [k]; omega
  · refine ⟨(⟨s.x+1,by omega⟩,⟨s.y+s.size+1,by omega⟩),?_,.inl (.inr ⟨rfl,rfl⟩)⟩
    simp only [Tile.cells,Tile.band,mem_compl_iff,mem_ofPred_eq]; omega
  · intro q h
    exact (le_total q.1.val (s.x+1)).imp (fun v ↦ ⟨h,v⟩) (fun v ↦ ⟨h,v⟩)
  · intro u h v w n
    simp only [linked,squareStep,Fin.ext_iff] at n
    simp only [R,T,mem_ofPred_eq,h,w,true_and]
    omega
  · exact fun h ↦ (show ¬ s.x+1 ≤ s.x from by omega) h.2
  · intro h
    have : s.x+s.size ≤ s.x+1 := h.2
    omega
  · intro u h
    simp only [R,T,mem_inter_iff,mem_ofPred_eq,Tile.border,Tile.cells,Tile.band,
      Tile.core,mem_sdiff] at h
    simp only [k,l,mem_insert_iff,mem_singleton_iff,Prod.ext_iff,Fin.ext_iff]
    omega
  · simp only [i,j,k,l,ne_eq,Prod.ext_iff,Fin.ext_iff]; omega
  · apply Set.disjoint_left.mpr
    intro q
    simp only [i,j,k,l,Tile.core,Tile.cells,Tile.band,mem_ofPred_eq,mem_insert_iff,
      mem_compl_iff,Prod.ext_iff,Fin.ext_iff]
    omega
  simp only [linked,squareStep,k,l,Fin.ext_iff]; omega

end GroupOptimization.GeneralDeltaIP.Astra.Disk

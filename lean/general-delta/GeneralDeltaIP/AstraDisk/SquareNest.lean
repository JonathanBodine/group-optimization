import GeneralDeltaIP.AstraDisk.SquarePath

/-! # Comparing the closed disks of different square cycles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma DiskSide.compare {D : Set Sphere} (h : DiskSide D W) (r : Region Qᶜ U)
    (off : Q ⊆ (closure W)ᶜ) (sub : D ⊆ U) : closure W ⊆ U := by
  have hw := h.1.1.closure
  have hit : (U ∩ closure W).Nonempty := by
    by_contra no
    have f : frontier W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun x m ↦ no ⟨x,sub (h.2.1.le m),frontier_subset_closure m⟩
    have eq : D = ∅ := h.2.1.symm.trans f
    have v := h.1.2.2 univ isConnected_univ (subset_univ _)
      (by simp [eq])
    obtain ⟨x,l⟩ := r.1.nonempty
    exact no ⟨x,l,subset_closure (v ▸ mem_univ x)⟩
  exact r.include hw (fun _ m k ↦ off k m) hit

lemma Tile.coreCells (s : Tile m) : s.core ⊆ s.cells := by
  simp only [core,cells,band,subset_def,mem_ofPred_eq]
  intros
  omega

lemma Tile.nested (h : d.cells ⊆ s.core) : s.border ⊆ d.cellsᶜ :=
  fun _ m k ↦ m.2 (h k)

lemma Tile.middle (h : s.expands 2 d) :
    ∃ f : Tile m, s.cells ⊆ f.core ∧ f.cells ⊆ d.core := by
  obtain ⟨x,y,z⟩ := h
  have := s.width
  have := d.right
  have := d.high
  have := d.left
  have := d.low
  let f : Tile m := ⟨d.x+1,d.y+1,s.size+2,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨f,?_,?_⟩ <;> simp only [f,cells,band,core,subset_def,mem_ofPred_eq] <;> intros <;> omega

lemma Tile.far {r : Tile m} (h : s.expands 2 d) (sub : s.band 3 ⊆ r.cells) :
    r.border ⊆ d.cellsᶜ := by
  obtain ⟨x,y,z⟩ := h
  have := d.right
  have := d.high
  have := d.left
  have := d.low
  have low : (⟨d.x-1,by omega⟩,⟨d.y-1,by omega⟩) ∈ r.cells :=
    sub (by simp only [band,mem_ofPred_eq]; omega)
  have high : (⟨_,d.right⟩,⟨_,d.high⟩) ∈ r.cells :=
    sub (by simp only [band,mem_ofPred_eq]; omega)
  intro u m k
  apply m.2
  simp only [cells,band,core,mem_ofPred_eq] at low high k ⊢
  omega

structure TileRegions (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere)
    (B : Squares m → Set V) (Q F : Tile m → Set Sphere) : Prop where
  loop : ∀ s, SquareLoop H t p J B s (Q s)
  inside : ∀ s, DiskSide (Q s) (F s)
  core : ∀ s, modelTrace H t p J B s.core ⊆ F s
  outside : ∀ s, modelTrace H t p J B s.cellsᶜ ⊆ (closure (F s))ᶜ

namespace TileRegions
variable {Q F : Tile m → Set Sphere} (h : TileRegions H t p J B Q F)
include h

lemma off (sub : d.border ⊆ s.cellsᶜ) : Q d ⊆ (closure (F s))ᶜ :=
  (h.loop d).cover.trans ((modelTrace.mono sub).trans (h.outside s))

lemma nested (sub : d.cells ⊆ s.core) : closure (F d) ⊆ F s :=
  (h.inside d).compare (h.inside s).1 (h.off (Tile.nested sub))
    ((h.loop d).cover.trans ((modelTrace.mono (sdiff_subset.trans sub)).trans (h.core s)))

lemma apart (dis : Disjoint d.cells s.cells) : closure (F d) ⊆ (closure (F s))ᶜ :=
  (h.inside d).compare ((h.loop s).simple.outside (h.inside s).1).symm.region
    (h.off (fun _ n ↦ Set.disjoint_left.mp dis.symm n.1))
    (h.off (fun _ n ↦ Set.disjoint_left.mp dis n.1))

end TileRegions

end GroupOptimization.GeneralDeltaIP.Astra.Disk

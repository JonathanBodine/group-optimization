import GeneralDeltaIP.AstraDisk.Tree

/-! # A grid in the node graph (D.22) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Tracks Wall Subdivision
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V}
    {r l u v w m : ℕ} {W : Drawing a b H r}

def startX (q : Squares m) := 4*q.1.val + 3
def startY (q : Squares m) := 2*q.2.val + 2

def blockSites (r : ℕ) (q : Squares m) := tiles r (startX q) (startY q)

lemma blockSeparate (q q' : Squares m) (ne : q ≠ q') :
    Disjoint (blockSites r q) (blockSites r q') := by
  apply disjoint_left.mpr
  intro p h h'
  simp only [blockSites,tiles,startX,startY,rect,Perimeter.box,mem_ofPred] at h h'
  exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

lemma blockNeighbors (W : Drawing a b H r) (q q' : Squares m) (step : squareStep q q')
    (fit : Fits r (startX q) (startY q)) :
    ∃ x ∈ owned W (blockSites r q), ∃ y ∈ owned W (blockSites r q'), Adj a b H x y := by
  obtain ⟨l,u,v,w⟩ := fit
  let x := startX q
  let y := startY q
  rcases step with ⟨s,t⟩|⟨s,t⟩
  · obtain ⟨p,hp,hp'⟩ := boxPoint (r := r) (x := x+3) (y := y)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨b,hb,hb'⟩ := boxPoint (r := r) (x := x+4) (y := y)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨i,hi,hi'⟩ := (wallSteps r p b).mpr (Or.inl ⟨by omega,by omega⟩)
    apply owned_step W (i := i)
    · rw [hi]
      exact ⟨by omega,by omega,by omega,by omega⟩
    rw [hi']
    simp only [blockSites,tiles,rect,Perimeter.box,mem_ofPred,hb,hb',x,y,startX,startY]
    omega
  · obtain ⟨p,hp,hp'⟩ := boxPoint (r := r) (x := x+1) (y := y+1)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨b,hb,hb'⟩ := boxPoint (r := r) (x := x+1) (y := y+2)
      (by omega) (by omega) (by omega) (by omega)
    have parity : (x+y)%2 = 1 := by unfold x y startX startY; omega
    obtain ⟨i,hi,hi'⟩ := (wallSteps r p b).mpr (Or.inr ⟨by omega,by omega,by omega⟩)
    apply owned_step W (i := i)
    · rw [hi]
      exact ⟨by omega,by omega,by omega,by omega⟩
    rw [hi']
    simp only [blockSites,tiles,rect,Perimeter.box,mem_ofPred,hb,hb',x,y,startX,startY]
    omega

lemma denseNodeGrid [Finite V] (d : Divides a b H C t) (small : ∀ A ∈ t '' H, A.ncard ≤ 3)
    (W : Drawing a b H r) (corners : ∀ i, ∃ x ∈ C, endPoint W i x)
    (size : 2*m+2 ≤ r) : NodeGrid a b H t (outline W) m := by
  let X := fun q : Squares m ↦ owned W (blockSites r q)
  have fit (q : Squares m) : Fits r (startX q) (startY q) := by
    constructor <;> simp only [startX,startY] <;> omega
  have sub (q : Squares m) : X q ⊆ vertices a b H :=
    (image_subset_range _ _).trans (endsInside a b H r W (by omega))
  have sep : Pairwise fun i j ↦ Disjoint (X i) (X j) :=
    fun i j ne ↦ owned_disjoint W (blockSeparate i j ne)
  have ht (q) : Tied a b H (X q) := (fit q).connected W
  have hn (q) : (X q ∩ nodes H t).Nonempty := (fit q).roomNode d small W corners
  refine ⟨X,sep,fun q ↦ ⟨sub q,ht q,(fit q).offRim W,hn q,
    nodeTree (hn q) (d.project (sub q) (ht q) (hn q))⟩,?_⟩
  intro q q' h
  have near := blockNeighbors W q q' h (fit q)
  refine ⟨near,?_⟩
  obtain ⟨x,hx,y,hy,adj⟩ := near
  have ne : q ≠ q' := by rintro rfl; rcases h with h|h <;> omega
  exact (projectionsAndHulls d).2.2.1 _ (sub q) (ht q) (hn q) |>.2.1
    _ (sub q') (ht q') (hn q') (sep ne) x hx y hy adj

theorem gridInNodeGraph : GridInNodeGraph := by
  intro E V _ a b H C t d small h _ _ W corners
  exact denseNodeGrid d small W corners (by omega)

end GroupOptimization.GeneralDeltaIP.Astra.Disk

import GeneralDeltaIP.AstraDisk.RoomTiles

/-! # Four disjoint connected sets from every room to the corners -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Tracks Wall Subdivision
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V}
    {r l u v w m : ℕ} {W : Drawing a b H r}

variable {x y : ℕ}

def tiles (r x y : ℕ) := rect r x (x+3) y (y+1)

def quarter (r x y : ℕ) : Fin 4 → Set (Site r) :=
  ![rect r 1 (x+1) 1 y, rect r (x+2) (2*r) 1 y,
    rect r (x+2) (2*r) (y+1) r, rect r 1 (x+1) (y+1) r]

structure Fits (r x y : ℕ) : Prop where
  left : 3 ≤ x
  right : x+5 ≤ 2*r
  low : 2 ≤ y
  high : y+2 ≤ r

lemma quarter_disjoint (W : Drawing a b H r) (x y : ℕ) :
    Pairwise fun i j ↦ Disjoint (owned W (quarter r x y i)) (owned W (quarter r x y j)) := by
  intro i j ne
  apply owned_disjoint
  apply disjoint_left.mpr
  intro p hi hj
  fin_cases i <;> fin_cases j <;> simp [quarter,rect,Perimeter.box] at hi hj ne <;> omega

namespace Fits

variable (fit : Fits r x y)
include fit

lemma connected (W : Drawing a b H r) : Tied a b H (owned W (tiles r x y)) := by
  obtain ⟨_,_,_,_⟩ := fit
  apply rectangular W <;> omega

lemma offRim (W : Drawing a b H r) : Disjoint (owned W (tiles r x y)) (outline W) := by
  obtain ⟨_,_,_,_⟩ := fit
  apply disjoint_left.mpr
  rintro _ h ⟨p,hp,rfl⟩
  have hm := owned_mem.mp h
  rcases p with p|⟨i,j⟩
  · change rimSite p at hp
    change p ∈ tiles r x y at hm
    simp only [tiles,rect,Perimeter.box,mem_ofPred, rimSite] at hm hp
    omega
  change rimLink i at hp
  change lo r i ∈ tiles r x y at hm
  simp only [tiles,rect,Perimeter.box,mem_ofPred, rimLink] at hm hp
  omega

lemma cornerIn (W : Drawing a b H r) (i : Fin 4) {p} (hp : endPoint W i p) :
    p ∈ owned W (quarter r x y i) := by
  obtain ⟨_,_,_,_⟩ := fit
  obtain ⟨v,hv,rfl⟩ := hp
  apply owned_mem.mpr
  change v ∈ quarter r x y i
  fin_cases i <;> simp [corner,quarter,rect,Perimeter.box] at hv ⊢ <;> omega

lemma quarterTied (W : Drawing a b H r) (i : Fin 4) :
    Tied a b H (owned W (quarter r x y i)) := by
  obtain ⟨_,_,_,_⟩ := fit
  fin_cases i <;> simp [quarter]
  · apply rectangular W <;> omega
  · apply rectangular W <;> omega
  · apply rectangular W <;> omega
  · apply rectangular W <;> omega

lemma meet (W : Drawing a b H r) (i : Fin 4) :
    (owned W (tiles r x y) ∩ owned W (quarter r x y i)).Nonempty := by
  obtain ⟨_,_,_,_⟩ := fit
  let c := ![x,x+2,x+2,x] i
  let b := ![y,y,y+1,y+1] i
  have inside : 2 ≤ c ∧ c < 2*r ∧ 1 ≤ b ∧ b ≤ r := by
    fin_cases i <;> simp [c,b] <;> omega
  obtain ⟨s,hs,hs'⟩ := boxPoint inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  refine ⟨W.nodes (.inl s),owned_mem.mpr ?_,owned_mem.mpr ?_⟩
  · change s ∈ tiles r x y
    fin_cases i <;> simp [c,b,tiles,rect,Perimeter.box] at hs hs' ⊢ <;> omega
  change s ∈ quarter r x y i
  fin_cases i <;> simp [c,b,quarter,rect,Perimeter.box] at hs hs' ⊢ <;> omega

end Fits

end GroupOptimization.GeneralDeltaIP.Astra.Disk

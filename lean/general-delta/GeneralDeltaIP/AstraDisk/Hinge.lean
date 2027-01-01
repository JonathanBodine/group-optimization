import GeneralDeltaIP.AstraDisk.FringeJoin

/-! # The two extreme columns have opposite parity -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

lemma endsParity (i : Grid.Vertex n) (r : ℕ) : west i % 2 = 1 ∧ east r i % 2 = 0 := by
  unfold west east
  split <;> omega

lemma hinge.down (a : Bool) (wl : 1 ≤ l) (eu : u ≤ 2*r) (bl : 2 ≤ y-1) (ht : y < r)
    (par : l%2 = 1 ∧ u%2 = 0) (P : Site r) (m : l ≤ col P ∧ col P ≤ u)
    (k : row P = y) (q : hinge l x y a P) :
    ∃ e, l ≤ col (lo r e) ∧ col (lo r e) ≤ u ∧ row (lo r e)+1 = y ∧
      l ≤ col (hi r e) ∧ col (hi r e) ≤ u ∧ row (hi r e) = y ∧ hinge l x y a (hi r e) := by
  have endPt : ∃ z, l ≤ z ∧ z ≤ u ∧ (z+(y-1))%2 = 1 ∧ (z ≤ cut x a ↔ (l+y)%2 = 0) := by
    unfold hinge at q
    by_cases e : (l+y)%2 = 0
    · exact ⟨l,by omega⟩
    exact ⟨u,by omega⟩
  obtain ⟨z,h,g,d,n⟩ := endPt
  obtain ⟨e,i,j,s,t⟩ := verticalAt (r := r) (by omega) (by omega) bl (by omega) d
  exact ⟨e,by unfold hinge; omega⟩

lemma hinge.up (a : Bool) (wl : 1 ≤ l) (eu : u ≤ 2*r) (bl : 2 ≤ y) (ht : y+1 < r)
    (par : l%2 = 1 ∧ u%2 = 0) (P : Site r) (m : l ≤ col P ∧ col P ≤ u)
    (k : row P = y) (q : ¬ hinge l x y a P) :
    ∃ e, l ≤ col (hi r e) ∧ col (hi r e) ≤ u ∧ row (hi r e) = y+1 ∧
      l ≤ col (lo r e) ∧ col (lo r e) ≤ u ∧ row (lo r e) = y ∧ ¬ hinge l x y a (lo r e) := by
  have endPt : ∃ z, l ≤ z ∧ z ≤ u ∧ (z+y)%2 = 1 ∧ ¬ (z ≤ cut x a ↔ (l+y)%2 = 0) := by
    unfold hinge at q
    by_cases e : (l+y)%2 = 0
    · exact ⟨u,by omega⟩
    exact ⟨l,by omega⟩
  obtain ⟨z,h,g,d,n⟩ := endPt
  obtain ⟨e,i,j,s,t⟩ := verticalAt (r := r) (by omega) (by omega) bl ht d
  exact ⟨e,by unfold hinge; omega⟩

lemma hinge.connected (i : Grid.Vertex n) (good : Proper r n) (low : 1 ≤ b) (high : t ≤ r)
    (left : b+7 ≤ y) (right : y+7 ≤ t) (a : Bool) :
    joined {P ∈ rect r (west i) (east r i) b t | hinge (west i) x y a P} ∧
    joined {P ∈ rect r (west i) (east r i) b t | ¬ hinge (west i) x y a P} := by
  have c := good.coord i
  have cv := hinge.convexRows (r := r) (west i) x y a b t (east r i)
  have par := endsParity i r
  constructor
  · have conn := Perimeter.rectTied r (west i) (east r i) b (y-1) (by omega) (by omega)
      (by omega) low (by omega) (by omega)
    refine joined.fringe conn ?_ cv.1 ?_
    · intro P m
      simp only [rect,Perimeter.box,mem_ofPred_eq,hinge] at m ⊢
      omega
    intro P m n
    have k : row P = y := by
      simp only [rect,Perimeter.box,mem_ofPred_eq,hinge] at m n
      omega
    obtain ⟨e,h⟩ := hinge.down a (by omega) (by omega) (by omega) (by omega) par P
      ⟨m.1.1,m.1.2.1⟩ k m.2
    refine ⟨e,.inl ?_⟩
    simp only [rect,Perimeter.box,mem_ofPred_eq]
    exact ⟨by omega,⟨by omega,h.2.2.2.2.2.2⟩,by omega⟩
  have conn := Perimeter.rectTied r (west i) (east r i) (y+1) t (by omega) (by omega)
    (by omega) (by omega) (by omega) high
  refine joined.fringe conn ?_ cv.2 ?_
  · intro P m
    simp only [rect,Perimeter.box,mem_ofPred_eq,hinge] at m ⊢
    omega
  intro P m n
  have k : row P = y := by
    simp only [rect,Perimeter.box,mem_ofPred_eq,hinge] at m n
    omega
  obtain ⟨e,h⟩ := hinge.up a (by omega) (by omega) (by omega) (by omega) par P
    ⟨m.1.1,m.1.2.1⟩ k m.2
  refine ⟨e,.inr ?_⟩
  simp only [rect,Perimeter.box,mem_ofPred_eq]
  exact ⟨by omega,⟨by omega,h.2.2.2.2.2.2⟩,by omega⟩

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

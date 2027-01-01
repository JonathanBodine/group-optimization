import GeneralDeltaIP.AstraDisk.SwitchPaired

/-! # Attaching a partial row to the correct side of a horizontal cut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

lemma touch_of_joined (s : Set (Site r)) (a : joined s) (h : X.Nonempty) (k : Y.Nonempty)
    (eq : X ∪ Y = s) (d : Disjoint X Y) : contact X Y := by
  obtain ⟨P,m⟩ := h
  obtain ⟨Q,n⟩ := k
  by_contra no
  have step (e) (l : lo r e ∈ s) (u : hi r e ∈ s) : lo r e ∈ X ↔ hi r e ∈ X := by
    constructor
    · intro p
      exact (eq.ge u).resolve_right (fun q ↦ no ⟨e,.inl ⟨p,q⟩⟩)
    intro q
    exact (eq.ge l).resolve_right (fun p ↦ no ⟨e,.inr ⟨p,q⟩⟩)
  have v := a (fun u ↦ if u ∈ X then 1 else 0) (fun e l u ↦ by simp [step e l u])
    P (eq.le (.inl m)) Q (eq.le (.inr n))
  simp [m,Set.disjoint_left.mp d.symm n] at v

lemma verticalAt (hx : 1 ≤ x) (hu : x ≤ 2*r) (hy : 2 ≤ y) (ht : y+1 < r)
    (odd : (x+y)%2 = 1) : ∃ e, col (lo r e) = x ∧ row (lo r e) = y ∧
      col (hi r e) = x ∧ row (hi r e) = y+1 := by
  obtain ⟨P,m,k⟩ := wallPoint hx hu (y := y) (by omega) (by omega) (.inr ⟨hy,by omega⟩)
  obtain ⟨Q,u,v⟩ := wallPoint hx hu (y := y+1) (by omega) (by omega) (.inr ⟨by omega,ht⟩)
  obtain ⟨e,l,h⟩ := (wallSteps r P Q).mpr (.inr ⟨by omega,by omega,by omega⟩)
  exact ⟨e,by rw [l,m],by rw [l,k],by rw [h,u],by rw [h,v]⟩

lemma joined.fringe (h : joined Y) (sub : Y ⊆ X) (conv : rowConvex X)
    (adj : ∀ P ∈ X, P ∉ Y → ∃ e,
      (lo r e ∈ Y ∧ hi r e ∈ X ∧ row P = row (hi r e)) ∨
      (hi r e ∈ Y ∧ lo r e ∈ X ∧ row P = row (lo r e))) : joined X := by
  intro f st P m Q n
  have all (p) (u : p ∈ X) : ∃ q ∈ Y, f p = f q := by
    by_cases w : p ∈ Y
    · exact ⟨p,w,rfl⟩
    obtain ⟨e,⟨k,l,v⟩|⟨k,l,v⟩⟩ := adj p u w
    · exact ⟨_,k,(wallLine _ p _ X f v (conv _ u _ l v) st).trans (st e (sub k) l).symm⟩
    exact ⟨_,k,(wallLine _ p _ X f v (conv _ u _ l v) st).trans (st e l (sub k))⟩
  obtain ⟨p,v,e⟩ := all P m
  obtain ⟨q,w,a⟩ := all Q n
  exact e.trans ((h f (fun e m n ↦ st e (sub m) (sub n)) p v q w).trans a.symm)

def hinge (l x y : ℕ) (a : Bool) (P : Site r) :=
  row P < y ∨ row P = y ∧ (col P ≤ cut x a ↔ (l+y)%2 = 0)

lemma hinge.convexRows (l x y : ℕ) (a : Bool) (b t u : ℕ) :
    rowConvex {P ∈ rect r l u b t | hinge l x y a P} ∧
    rowConvex {P ∈ rect r l u b t | ¬ hinge l x y a P} := by
  constructor <;> intro P m Q n eq T v w z <;>
    simp only [rect,Perimeter.box,mem_ofPred_eq,hinge,v,← eq] at m n ⊢ <;> omega

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

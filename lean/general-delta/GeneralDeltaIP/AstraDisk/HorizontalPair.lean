import GeneralDeltaIP.AstraDisk.Hinge

/-! # Changing a horizontal cut, including the first and last wall columns -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

lemma above.good (g : Proper r n) (h : above i j) (a : Bool)
    (l : south i + 7 ≤ y) (u : y + 7 ≤ north r j) (x : ℕ) :
    GoodPair r i j (hinge (west i) x y a) := by
  have c := g.coord i
  have d := g.coord j
  have e := h.ends r
  let f := hinge (r := r) (west i) x y a
  have p : Portion r i j (lower r i j f) := by
    refine ⟨⟨west i,east r i,south i,south i+4,le_rfl,by omega,le_rfl,
      le_rfl,by omega,by omega,?_,.inl rfl,.inl rfl,.inl rfl,.inr h⟩⟩
    rw [lower,h.span g]
    intro P m
    simp only [rect,Perimeter.box,mem_ofPred_eq,f,hinge] at m ⊢
    omega
  have q : Portion r j i (upper r i j f) := by
    refine ⟨⟨west j,east r j,north r j-4,north r j,le_rfl,by omega,le_rfl,
      by omega,by omega,le_rfl,?_,.inl rfl,.inl rfl,.inr h,.inl rfl⟩⟩
    rw [upper,h.span g]
    intro P m
    simp only [rect,Perimeter.box,mem_ofPred_eq,f,hinge] at m ⊢
    omega
  have both := hinge.connected (x := x) i g (by omega) (by omega) l u a
  refine ⟨p,q,?_,?_,?_⟩
  · rw [lower,h.span g]
    exact both.1
  · rw [upper,h.span g]
    exact both.2
  apply touch_of_joined (cell r i ∪ cell r j) _ (p.nonempty g) (q.nonempty g)
  · ext P
    simp only [mem_union,lower,upper,mem_ofPred_eq]
    tauto
  · exact Set.disjoint_left.mpr fun _ m n ↦ n.2 m.2
  rw [h.span g]
  apply Perimeter.rectTied <;> omega

lemma above.switch (g : Proper r n) (h : above i j) (m : P ∈ cell r i ∪ cell r j)
    (l : south i + 7 ≤ row P) (u : row P + 7 ≤ north r j) :
    PairSwitch P i j (hinge (west i) (col P) (row P)) := by
  refine ⟨.inr (.inl h),m,fun a ↦ h.good g a l u _,?_,?_⟩
  · have := (wallPoints r).1 P
    unfold Point at this
    have k : ¬ col P ≤ col P-1 := by omega
    by_cases d : (west i + row P)%2 = 0 <;> simp [hinge,cut,d,k]
  intro Q n
  by_cases e : row Q = row P
  · simp only [hinge,cut.preserve P Q n e]
  simp [hinge,e]

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

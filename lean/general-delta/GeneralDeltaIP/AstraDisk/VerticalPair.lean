import GeneralDeltaIP.AstraDisk.SwitchPaired

/-! # Changing one vertical cut in a single row -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

def notch (v x y : ℕ) (a : Bool) (P : Site r) :=
  col P ≤ if row P = y then cut x a else v

lemma joined.strip (w : 1 ≤ l) (e : l+3 ≤ u) (h : u ≤ 2*r)
    (low : 1 ≤ b) (ht : b ≤ t) (high : t ≤ r)
    (inc : rect r l u b t ⊆ X) (bound : ∀ P ∈ X, b ≤ row P ∧ row P ≤ t)
    (conv : rowConvex X) : joined X := by
  apply joined.line (Perimeter.rectTied _ _ _ _ _ w e h low ht high) inc conv
  intro P m
  obtain ⟨z,y⟩ := bound P m
  obtain ⟨Q,f,g⟩ := wallPoint (x := l+1) (y := row P) (r := r) (by omega) (by omega)
    (by omega) (by omega) (.inl ⟨by omega,by omega⟩)
  exact ⟨Q,by simp only [Perimeter.box,mem_ofPred_eq]; omega,g.symm⟩

lemma across.good (g : Proper r n) (h : across i j) (a : Bool)
    (l : west i + 7 ≤ x) (u : x + 7 ≤ east r j) (y : ℕ) :
    GoodPair r i j (notch (east r i) x y a) := by
  have c := g.coord i
  have d := g.coord j
  have s := h.ends r
  have b := cut.bounds x a
  have L : rect r (west i) (west i+4) (south i) (north r i) ⊆
      lower r i j (notch (east r i) x y a) := by
    rw [lower,h.span g]
    intro P m
    simp only [rect,Perimeter.box,mem_ofPred_eq,notch] at m ⊢
    split <;> omega
  have R : rect r (east r j-4) (east r j) (south j) (north r j) ⊆
      upper r i j (notch (east r i) x y a) := by
    rw [upper,h.span g]
    intro P m
    simp only [rect,Perimeter.box,mem_ofPred_eq,notch] at m ⊢
    split <;> omega
  constructor
  · exact ⟨⟨_,_,_,_,le_rfl,by omega,by omega,le_rfl,by omega,le_rfl,L,
      .inl rfl,.inr h,.inl rfl,.inl rfl⟩⟩
  · exact ⟨⟨_,_,_,_,by omega,by omega,le_rfl,le_rfl,by omega,le_rfl,R,
      .inr h,.inl rfl,.inl rfl,.inl rfl⟩⟩
  · refine joined.strip (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) L ?_ ?_
    · rw [lower,h.span g]
      exact fun _ m ↦ m.1.2.2
    rw [lower,h.span g]
    intro P m Q k w T e r₁ r₂
    simp only [rect,Perimeter.box,mem_ofPred_eq,notch,e,← w] at m k ⊢
    omega
  · refine joined.strip (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R ?_ ?_
    · rw [upper,h.span g]
      intro P m
      have := m.1.2.2
      omega
    rw [upper,h.span g]
    intro P m Q k w T e r₁ r₂
    simp only [rect,Perimeter.box,mem_ofPred_eq,notch,e,← w] at m k ⊢
    omega
  have choice : ∃ v, south i < v ∧ v < north r i ∧ v ≠ y := by
    by_cases n : south i + 1 = y
    · exact ⟨south i+2,by omega,by omega,by omega⟩
    exact ⟨south i+1,by omega,by omega,n⟩
  obtain ⟨v,hv,hv',no⟩ := choice
  rw [lower,upper,h.span g]
  apply horLink (x := east r i) (y := v) (by omega) (by omega) (by omega) (by omega) <;>
    intro P m k <;> simp only [rect,Perimeter.box,mem_ofPred_eq,notch,k,ite_eq_right no] <;> omega

lemma across.switch (g : Proper r n) (h : across i j) (m : P ∈ cell r i ∪ cell r j)
    (l : west i + 7 ≤ col P) (u : col P + 7 ≤ east r j) :
    PairSwitch P i j (notch (east r i) (col P) (row P)) := by
  refine ⟨.inl h,m,fun a ↦ h.good g a l u _,?_,?_⟩
  · have := (wallPoints r).1 P
    simp [notch,cut]
    unfold Point at this
    omega
  intro Q n
  by_cases e : row Q = row P
  · simp only [notch,e,ite_true]
    exact cut.preserve P Q n e
  simp [notch,e]

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

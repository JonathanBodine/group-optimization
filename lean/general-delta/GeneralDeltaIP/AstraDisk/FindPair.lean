import GeneralDeltaIP.AstraDisk.HorizontalPair
import GeneralDeltaIP.AstraDisk.VerticalPair

/-! # Choosing a suitable adjacent block without shifting the whole grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

lemma Proper.byColumn (g : Proper r n) (m : P ∈ cell r i) (h : spans (2*r) (col P)) :
    ∃ j k f, PairSwitch P j k (n := n) f := by
  have c := g.coord i
  have ci : west i ≤ col P ∧ col P ≤ east r i := ⟨m.1,m.2.1⟩
  by_cases f : i.1.val < n ∧ west i + 7 ≤ col P
  · let j : Grid.Vertex n := (⟨i.1.val+1,by omega⟩,i.2)
    have a : across i j := ⟨rfl,rfl⟩
    have := a.ends r
    have := g.coord j
    exact ⟨_,_,_,a.switch g (.inl m) f.2 (by omega)⟩
  have pos : 0 < i.1.val := by
    have := g.1
    unfold west at f
    unfold spans at h
    omega
  let j : Grid.Vertex n := (⟨i.1.val-1,by omega⟩,i.2)
  have a : across j i := ⟨by simp only [j]; omega,rfl⟩
  have := a.ends r
  have := g.coord j
  have eu : col P + 7 ≤ east r i := by
    by_cases e : i.1.val = n
    · rw [east,ite_eq_left e]
      have := h.2
      omega
    omega
  exact ⟨_,_,_,a.switch g (.inr m) (by omega) eu⟩

lemma Proper.byRow (g : Proper r n) (m : P ∈ cell r i) (h : spans r (row P)) :
    ∃ j k f, PairSwitch P j k (n := n) f := by
  have c := g.coord i
  have ci : south i ≤ row P ∧ row P ≤ north r i := m.2.2
  by_cases f : i.2.val < n ∧ south i + 7 ≤ row P
  · let j : Grid.Vertex n := (i.1,⟨i.2.val+1,by omega⟩)
    have a : above i j := ⟨rfl,rfl⟩
    have := a.ends r
    have := g.coord j
    exact ⟨_,_,_,a.switch g (.inl m) f.2 (by omega)⟩
  have pos : 0 < i.2.val := by
    have := g.1
    unfold south at f
    unfold spans at h
    omega
  let j : Grid.Vertex n := (i.1,⟨i.2.val-1,by omega⟩)
  have a : above j i := ⟨rfl,by simp only [j]; omega⟩
  have := a.ends r
  have := g.coord j
  have eu : row P + 7 ≤ north r i := by
    by_cases e : i.2.val = n
    · rw [north,ite_eq_left e]
      have := h.2
      omega
    omega
  exact ⟨_,_,_,a.switch g (.inr m) (by omega) eu⟩

lemma Proper.find (g : Proper r n) (h : noncorner P) :
    ∃ i j f, PairSwitch P i j (n := n) f :=
  h.elim (g.byColumn (g.contains P)) (g.byRow (g.contains P))

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

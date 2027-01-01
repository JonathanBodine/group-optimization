import GeneralDeltaIP.AstraDisk.BlockGrid

/-! # Exterior wall contacts left by a switch -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

structure Portion (r : ℕ) (i j : Grid.Vertex n) (X : Set (Site r)) : Prop where
  core : ∃ l u b t, west i ≤ l ∧ l+3 ≤ u ∧ u ≤ east r i ∧
    south i ≤ b ∧ b+3 ≤ t ∧ t ≤ north r i ∧ rect r l u b t ⊆ X ∧
    (l = west i ∨ across j i) ∧ (u = east r i ∨ across i j) ∧
    (b = south i ∨ above j i) ∧ (t = north r i ∨ above i j)

lemma Portion.nonempty (p : Portion r i j X) (h : Proper r n) : X.Nonempty := by
  obtain ⟨l,u,b,t,m,w,e,s,z,f,sub,_⟩ := p.core
  have := h.coord i
  obtain ⟨P,a,d⟩ := wallPoint (x := l+1) (y := b) (r := r) (by omega) (by omega)
    (by omega) (by omega) (.inl ⟨by omega,by omega⟩)
  exact ⟨P,sub (by simp only [rect,Perimeter.box,mem_ofPred_eq]; omega)⟩

lemma Portion.outgoing (p : Portion r i j X) (h : Proper r n) (adj : near i k) (ne : k ≠ j) :
    contact X (cell r k) := by
  obtain ⟨l,u,b,t,m,w,e,s,z,f,sub,left,right,low,high⟩ := p.core
  have ci := h.coord i
  have ck := h.coord k
  have ext : ¬ (k.1.val = j.1.val ∧ k.2.val = j.2.val) :=
    fun eq ↦ ne (Prod.ext (Fin.ext eq.1) (Fin.ext eq.2))
  apply contact.expand _ sub Subset.rfl
  rcases adj with a|a|a|a
  · have := a.ends r
    have eq : u = east r i := by
      simp only [across,Fin.ext_iff] at a right
      omega
    apply horLink (x := u) (y := b+1) (by omega) (by omega) (by omega) (by omega) <;>
      intro P hp k <;> simp only [cell,rect,Perimeter.box,mem_ofPred_eq] <;> omega
  · have := a.ends r
    have eq : t = north r i := by
      simp only [above,Fin.ext_iff] at a high
      omega
    apply verLink (x := l+1) (y := t) (by omega) (by omega) (by omega) (by omega) <;>
      intro P hp k g <;> simp only [cell,rect,Perimeter.box,mem_ofPred_eq] <;> omega
  · have := a.ends r
    have eq : l = west i := by
      simp only [across,Fin.ext_iff] at a left
      omega
    apply contact.rev
    apply horLink (x := east r k) (y := b+1) (by omega) (by omega) (by omega) (by omega) <;>
      intro P hp k <;> simp only [cell,rect,Perimeter.box,mem_ofPred_eq] <;> omega
  have := a.ends r
  have eq : b = south i := by
    simp only [above,Fin.ext_iff] at a low
    omega
  apply contact.rev
  apply verLink (x := l+1) (y := north r k) (by omega) (by omega) (by omega) (by omega) <;>
    intro P hp k g <;> simp only [cell,rect,Perimeter.box,mem_ofPred_eq] <;> omega

lemma Proper.portion (h : Proper r n) (i : Grid.Vertex n) : Portion r i i (cell r i) := by
  have := h.coord i
  exact ⟨⟨_,_,_,_,le_rfl,by omega,le_rfl,le_rfl,by omega,le_rfl,Subset.rfl,
    .inl rfl,.inl rfl,.inl rfl,.inl rfl⟩⟩

lemma near.ne (h : near i j) : i ≠ j := by
  rintro rfl
  unfold near across above at h
  omega

lemma Proper.bridge (h : Proper r n) (a : near i j) : contact (cell r i) (cell r j) :=
  (h.portion i).outgoing h a a.ne.symm

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

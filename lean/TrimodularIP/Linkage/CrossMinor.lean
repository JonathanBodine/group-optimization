import TrimodularIP.Linkage.Match

/-! # Three-column restrictions at a crossing -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem Turn.twoLifts (ht : Turn D I z d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j) (hx' : Below D x z) (hy' : Below D y z) :
    Joint D ![x,y,d] := by
  obtain ⟨a,ha,ha'⟩ := ht.active
  have hd (i) (hi : i ∈ I) : position D i d = 0 := mem_kernel.mp ht.kernel i hi
  refine ⟨![i,j,a],?_,?_⟩
  · intro s t
    fin_cases s <;> fin_cases t <;> simp [on_site h hx hi,on_site h hx hj,on_site h hy hi,
      on_site h hy hj,hne,hne.symm,hx' _ ha,hy' _ ha,ha',hd _ hi,hd _ hj]
  intro w hz hp
  have hk : w ∈ Projection.kernel D I := by
    apply mem_kernel.mpr
    intro l hl
    by_cases hli : l = i
    · subst l;exact hp 0
    by_cases hlj : l = j
    · subst l;exact hp 1
    apply hz l
    intro s
    fin_cases s <;> simp [on_site h hx hl,on_site h hy hl,hli,hlj,hd _ hl]
  obtain ⟨s,rfl⟩ := ht.line w hk (by
    intro l hl hld
    apply hz l
    intro s
    fin_cases s <;> simp [hx' _ hl,hy' _ hl,hld])
  have hs : position D a (s • d) = 0 := hp 2
  simp [ha'] at hs
  simp [hs]

namespace Crossing
variable (hc : Crossing D F I i j x y d) (h : LocalData D F γ I)
include hc h

theorem parts : x ∈ Lifts D I i ∧ y ∈ Lifts D I j ∧
    Below D x (x+y) ∧ Below D y (x+y) := by
  obtain ⟨_,_,_,hx,hy⟩ := hc.selected
  exact ⟨hx.1,hy.1,below_add (hx.mem h).1 (hy.mem h).1,by
    rw [add_comm];exact below_add (hy.mem h).1 (hx.mem h).1⟩

variable (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
include hi hj hne

theorem joint : Joint D ![x,y,d] := by
  obtain ⟨hx,hy,hb,hb'⟩ := hc.parts h
  exact hc.incident.twoLifts h hi hj hne hx hy hb hb'

theorem common (hx : centered F k x = 2/3) (hy : centered F k y = 2/3) :
    centered F k d = -1 := by
  obtain ⟨a,hax,hay,had⟩ := hc.first
  obtain ⟨b,hby,hbx,hbd⟩ := hc.second
  rcases hc.incident.ternary h k with e|e|e
  · exact e
  · have hh := Caps.centeredMinor h.rows (hc.joint h hi hj hne) ![a,b,k] ![0,1,2]
    norm_num [Matrix.det_fin_three,hax,hay,had,hbx,hby,hbd,hx,hy,e] at hh
  exact (hc.incident.not_opposite h hi (hc.parts h).1 (hc.parts h).2.2.1 hax hx had e).elim

theorem position_forbidden (hx : position D a x = 1) (hy : position D a y = 1) : False := by
  obtain ⟨k,hkx,hky,hkd⟩ := hc.first
  obtain ⟨l,hly,hlx,hld⟩ := hc.second
  have hzero : position D a d = 0 := by
    by_contra hn
    have hz := hc.incident.avoids h hi (hc.parts h).1 (hc.parts h).2.2.1 hkx hkd hc.recession a hn
    linarith
  have hh := (hc.joint h hi hj hne).minor h.rows ![.inr k,.inr l,.inl a] ![0,1,2]
  have hp' (x) : (stacked D F *ᵥ x) (.inl a) = position D a x := rfl
  norm_num [Matrix.det_fin_three,Caps.stacked_center,hp',hkx,hky,hkd,hlx,hly,hld,hx,hy,hzero] at hh

end Crossing

end GroupOptimization.TrimodularIP.Linkage

import TrimodularIP.Linkage.Four

/-! # Small determinants for adjacent directions (Appendix C.2) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


structure Pattern (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (x y z d e : Fin n → ℝ) (k l m : κ) : Prop where
  neighbor : Neighbor D I z d e
  joint : Joint D ![x,y,d,e]
  kx : centered F k x = 2/3
  lx : centered F l x = 2/3
  mx : centered F m x = -1/3
  ky : centered F k y = -1/3
  ly : centered F l y = -1/3
  my : centered F m y = -1/3
  kd : centered F k d = -1
  ld : centered F l d = 0
  md : centered F m d = 1
  ke : centered F k e = 0
  le : centered F l e = -1
  me : centered F m e = 1

namespace Pattern
open Caps

variable (hp : Pattern D F I x y z d e k l m) (h : LocalData D F γ I)
include hp h

set_option maxHeartbeats 700000 in
theorem decreases {q : κ} (hx : centered F q x = 2/3) (hy : centered F q y = 2/3) :
    (centered F q d = -1 ∧ centered F q e = 0) ∨
    (centered F q d = 0 ∧ centered F q e = -1) := by
  have h₁ : centered F q d ≠ 1 := by
    intro he
    have hh := centeredMinor h.rows hp.joint ![k,q] ![0,2]
    norm_num [Matrix.det_fin_two,hp.kx,hp.kd,hx,he] at hh
  have h₂ : centered F q e ≠ 1 := by
    intro he
    have hh := centeredMinor h.rows hp.joint ![l,q] ![0,3]
    norm_num [Matrix.det_fin_two,hp.lx,hp.le,hx,he] at hh
  rcases hp.neighbor.first.ternary h q with hd|hd|hd <;>
    rcases hp.neighbor.second.ternary h q with he|he|he
  · have hh := centeredMinor h.rows hp.joint ![k,l,q] ![1,2,3]
    norm_num [Matrix.det_fin_three,hp.ky,hp.kd,hp.ke,hp.ly,hp.ld,hp.le,hy,hd,he] at hh
  · exact .inl ⟨hd,he⟩
  · exact (h₂ he).elim
  · exact .inr ⟨hd,he⟩
  · have hh := centeredMinor h.rows hp.joint ![k,l,m,q] ![0,1,2,3]
    norm_num [det4,Matrix.det_fin_three,hp.kx,hp.ky,hp.kd,hp.ke,hp.lx,hp.ly,hp.ld,hp.le,
      hp.mx,hp.my,hp.md,hp.me,hx,hy,hd,he] at hh
  · exact (h₂ he).elim
  all_goals exact (h₁ hd).elim

set_option maxHeartbeats 750000 in
theorem noPosition (i : ι) (hx : position D i x = 1) (hy : position D i y = 1) : False := by
  have hh := hp.joint.minor h.rows ![.inr k,.inr l,.inr m,.inl i] ![0,1,2,3]
  have hp' (x) : (stacked D F *ᵥ x) (.inl i) = position D i x := rfl
  norm_num [det4,Matrix.det_fin_three,stacked_center,hp',hp.kx,hp.ky,hp.kd,hp.ke,hp.lx,hp.ly,
    hp.ld,hp.le,hp.mx,hp.my,hp.md,hp.me,hx,hy] at hh
  linarith [abs_le.mp hh,abs_le.mp ((hp.neighbor.first.bound h.rows).pos i),
    abs_le.mp ((hp.neighbor.second.bound h.rows).pos i)]

end Pattern

end GroupOptimization.TrimodularIP.Linkage

import TrimodularIP.Linkage.Pattern

/-! # Adjacent directions decreasing the two summands of a mask -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem extreme_drop (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hi : i ∈ I) (ha : Lower D I P i 1)
    (hp : P = triple F k l m) (hx : x ∈ Lifts D I i) (hb : Below D x z)
    (hk : centered F k x = 2/3) (hl : centered F l x = 2/3)
    (hc : Corner D I z) (hz : 0 ≤ realMat D *ᵥ z) (hopt : Optimal D I P z) :
    ∃ d, Turn D I z d ∧ centered F k d = -1 ∧ centered F l d = 0 ∧
      centered F m d = 1 ∧ P d = 0 := by
  have hd := down_of_not_strong h hx hk (ho.weak h hi ha _ _ _ hp)
  obtain ⟨d,ht,hn⟩ := (hd.up hb).at_turn hc
  exact ⟨d,ht,ht.rise h hopt hz hp hn hi hx hb hk hl⟩

theorem find_pattern (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (ha : Lower D I P i 1)
    (hp : P = triple F k l m) (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j)
    (hb : Below D x z) (hb' : Below D y z) (hk : centered F k x = 2/3)
    (hl : centered F l x = 2/3) (h₁ : P x = 1) (h₂ : P y = -1)
    (hc : Corner D I z) (hz : 0 ≤ realMat D *ᵥ z) (hopt : Optimal D I P z) :
    ∃ d e, Pattern D F I x y z d e k l m ∧ P d = 0 ∧ P e = 0 := by
  obtain ⟨d,hd,hkd,hld,hmd,hpd⟩ := extreme_drop h ho hi ha hp hx hb hk hl hc hz hopt
  obtain ⟨w,hw,hlw,_,_,hpw⟩ := extreme_drop h ho hi ha (hp.trans (triple.swap _ _ _ _))
    hx hb hl hk hc hz hopt
  obtain ⟨e,hn,hne',_⟩ := hd.neighbor hw hld (by linarith : centered F l w < 0)
  obtain ⟨hle,hke,hme,hpe⟩ := hn.second.rise h hopt hz (hp.trans (triple.swap _ _ _ _))
    hne' hi hx hb hl hk
  refine ⟨d,e,⟨hn,hn.joint h hi hj hne hx hy hb hb',hk,hl,?_,?_,?_,?_,
    hkd,hld,hmd,hke,hle,hme⟩,hpd,hpe⟩
  · rw [hp] at h₁
    simp only [triple,LinearMap.add_apply] at h₁
    linarith
  all_goals
    rw [hp] at h₂
    simp only [triple,LinearMap.add_apply] at h₂
    rcases lift_value h hy k with e|e <;> rcases lift_value h hy l with f|f <;>
      rcases lift_value h hy m with g|g <;> linarith

end GroupOptimization.TrimodularIP.Linkage

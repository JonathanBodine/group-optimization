import GeneralDeltaIP.SortedScore.Profit

/-! # Uncrossing terminal heights while preserving the sum of physical words -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Site

open Gain Matrix Circuits

variable {n k : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x y z : Fin n → ℤ}

private theorem pass_inf (ok : D.Valid) (hx : D.accepts h x) (hy : D.accepts r y)
    (hz : Circuit (null D.T) z) :
    Achieves z (realGain (x ⊓ y)) (realGain (x ⊔ y))
      (realGain z ⬝ᵥ realGain (shift D.a D.b D.c 1 (h ⊓ r))) := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨i,j,eq⟩ := endpoints g hz
  obtain ⟨l,u,interval⟩ := reading_interval z (x ⊓ y) (x ⊔ y)
    (fun _ ↦ inf_le_left.trans le_sup_left)
  have lo := (interval _).mp
    ⟨realGain x,fun a ↦ ⟨Int.cast_le.mpr inf_le_left,Int.cast_le.mpr le_sup_left⟩,hx.2.read hz⟩
  have hi := (interval _).mp
    ⟨realGain y,fun a ↦ ⟨Int.cast_le.mpr inf_le_right,Int.cast_le.mpr le_sup_right⟩,hy.2.read hz⟩
  apply (interval _).mpr
  have cast (w : Fin n → ℤ) : realGain z ⬝ᵥ realGain w = ((w ⬝ᵥ z : ℤ) : ℝ) := by
    rw [dotProduct_comm]
    simp [realGain,dotProduct]
  rw [cast]
  simp only [eq,Nat.cast_one,one_mul,Int.cast_le,Pi.inf_apply] at lo hi ⊢
  omega

theorem uncross (ok : D.Valid) (hx : D.accepts h x) (hy : D.accepts r y) :
    ∃ p q, D.accepts (h ⊓ r) p ∧ D.accepts (h ⊔ r) q ∧ p+q = x+y := by
  let l := x ⊓ y
  let u := x ⊔ y
  let w := shift D.a D.b D.c 1 (h ⊓ r)
  have ord (i) : realGain l i ≤ realGain u i := Int.cast_le.mpr (inf_le_left.trans le_sup_left)
  obtain ⟨v,hv⟩ := circuitIntervals D.T (realGain w) _ _ ord
    (fun z hz ↦ pass_inf ok hx hy hz)
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨tu,full,_⟩ := private_data g
  have bx : Inside (realGain (l-w)) (realGain (u-w)) ((realMatrix D.T)ᵀ *ᵥ v) := by
    intro i
    have h := hv i
    simp only [realGain,Pi.add_apply,Pi.sub_apply,Int.cast_sub] at h ⊢
    constructor <;> linarith
  obtain ⟨a,ha,v',eq⟩ := HeightsFrame.roundImage full tu v _ _ bx
  let p := a+w
  have fiber : Fiber D.T D.a D.b D.c 1 (h ⊓ r) p := by
    refine ⟨v',?_⟩
    change _ = realGain (a+w-w)
    rwa [add_sub_cancel_right]
  have box (i) : (D.I.lower i ≤ p i ∧ p i ≤ D.I.upper i) ∧
      D.I.lower i ≤ (x+y-p) i ∧ (x+y-p) i ≤ D.I.upper i := by
    have hl := ha i
    have xok := hx.1 i
    have yok := hy.1 i
    simp only [l,u,p,Pi.sub_apply,Pi.add_apply,Pi.inf_apply,Pi.sup_apply] at hl ⊢
    omega
  have res := (hx.total_one.add hy.total_one).2.residual fiber
  have e : h+r-(h ⊓ r) = h ⊔ r := by
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.inf_apply,Pi.sup_apply]
    omega
  rw [e] at res
  exact ⟨p,x+y-p,⟨fun i ↦ (box i).1,fiber⟩,⟨fun i ↦ (box i).2,res⟩,add_sub_cancel ..⟩

theorem supermodular (ok : D.Valid) (hh : D.feasible h) (hr : D.feasible r) :
    D.feasible (h ⊓ r) ∧ D.feasible (h ⊔ r) ∧
      D.score h + D.score r ≤ D.score (h ⊓ r) + D.score (h ⊔ r) := by
  obtain ⟨x,hx,px⟩ := attained hh
  obtain ⟨y,hy,py⟩ := attained hr
  obtain ⟨p,q,hp,hq,eq⟩ := uncross ok hx hy
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
  rw [← px,← py,← dotProduct_add,← eq,dotProduct_add]
  exact add_le_add hp.le_score hq.le_score

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Site

import TrimodularIP.Linkage.Common

/-! # Lemma 6.6(a), exclusion of certificates when all summands are free -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem adjacent_a (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hp : P = triple F k l m) (hi : i ∈ I) (hj : j ∈ I)
    (ha : Lower D I P i 1) (hb : UnitMin D I P j (-1))
    (fk : Free D I (centered F k)) (fl : Free D I (centered F l)) (fm : Free D I (centered F m)) :
    ¬ Certificate D F I {i,j} := by
  have hne : i ≠ j := by
    rintro rfl
    obtain ⟨_,r,hr,he⟩ := hb
    linarith [ha _ (lift_mem h hr)]
  have hp' := pair_pattern h ho hp hi hj hne ha hb fk fl fm
  have hnot (q : κ) (hu : Universal D I (centered F q) i)
      (hv : Universal D I (centered F q) j) : False := by
    obtain ⟨x,y,d,e,k',l',m',ht,fk',fl',_⟩ := hp' 0
    have hx := universal_apply hu ht.pair.first.1
    have hy := universal_apply hv ht.pair.second.1
    obtain ⟨w,v,_,hj',hv',_,he,hb⟩ := ht.common h ho.noTwo hi hj hne fk' fl' hx hy
    have hh : centered F q (v false) < centered F q x :=
      hj'.decrease (t := false) (show centered F q w < 0 by linarith) hv'
    linarith [universal_apply hu hb.1]
  have hs : ¬ Single D F I {i,j} := by
    rintro ⟨q,_,hh⟩
    exact hnot q (hh i (by simp)) (hh j (by simp))
  intro hc
  obtain ⟨Q,hq,hf,hl⟩ := hc.resolve_left hs
  have h₁ := hl i (by simp)
  have h₂ := hl j (by simp)
  obtain ⟨x,y,d,e,k',l',m',ht,fk',fl',hmin⟩ := hp' Q
  have hx := h₁ _ (ht.pair.first.mem h)
  have hy := h₂ _ (ht.pair.second.mem h)
  rcases hq with ⟨b,rfl⟩|⟨q,l,rfl⟩|⟨q,l,m,hq⟩
  · have he (x i) (hx : x ∈ Lifts D I i) (hl : 1 ≤ position D b x) : position D b x = 1 := by
      obtain ⟨r,hr,rfl⟩ := hx
      rcases position_bit h.rows hr.1 b with e|e <;> linarith
    exact ht.pattern.noPosition h b (he _ _ ht.pair.first.1 hx) (he _ _ ht.pair.second.1 hy)
  · exact hnot q (diff_universal h h₁) (diff_universal h h₂)
  obtain ⟨q',l'',m'',he,hx',hy'⟩ := shared_summand h ht.pair.first.1 ht.pair.second.1
    (show Q = triple F q l m from hq) hx hy
  obtain ⟨w,v,hw,hj',hv',hv'',he',hv⟩ := ht.common h ho.noTwo hi hj hne fk' fl' hx' hy'
  have ho' : Obstruction D F I Q := ⟨ho.noTwo,hf,i,hi,j,hj,hne,h₁,h₂,hs⟩
  exact hj'.block (s := false) (t := true) h hw (by decide) ho' h₁ h₂ he hx' hy' he'
    hv' hv'' (hmin _ hv)

end GroupOptimization.TrimodularIP.Linkage

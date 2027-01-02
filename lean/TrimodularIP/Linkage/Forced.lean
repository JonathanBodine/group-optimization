import TrimodularIP.Linkage.CrossMinor

/-! # Lemma 6.7(b), only matches certify a crossing pair -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


def Forced (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (d : Fin n → ℝ) (i j : ι) :=
  ¬ Single D F I {i,j} ∧
    ∀ P, UnitForm D F P → Free D I P → Lower D I P i 1 → Lower D I P j 1 → Match F P d

namespace Crossing

variable (hc : Crossing D F I i j x y d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)

include hc in
theorem nonnegative (hf : Free D I P) : 0 ≤ P d :=
  hf d ⟨hc.recession,fun i hi ↦ by rw [mem_kernel.mp hc.incident.kernel i hi];simp [bit]⟩

include hc h hi hj hne

omit hne in
theorem other (hk : centered F k d = -1) (hkx : centered F k x = 2/3)
    (hky : centered F k y = 2/3) (hl : centered F l d = 1) :
    centered F l x ≠ 2/3 ∧ centered F l y ≠ 2/3 := by
  obtain ⟨hx,hy,hb,hb'⟩ := hc.parts h
  exact ⟨fun e ↦ hc.incident.not_opposite h hi hx hb hkx e hk hl,
    fun e ↦ hc.incident.not_opposite h hj hy hb' hky e hk hl⟩

theorem not_sum (hp : P = triple F k l m) (hf : Free D I P)
    (h₁ : 1 ≤ P x) (h₂ : 1 ≤ P y) : False := by
  obtain ⟨hx,hy,_,_⟩ := hc.parts h
  obtain ⟨k,l,m,he,hkx,hky⟩ := shared_summand h hx hy hp h₁ h₂
  have hk := hc.common h hi hj hne hkx hky
  have hn := hc.nonnegative hf
  have he' := (he.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _)
  have ha := hits_two h hx he' h₁
  have hb := hits_two h hy he' h₂
  rw [he] at hn
  simp only [triple,LinearMap.add_apply] at hn
  have hr : centered F l d = 1 ∨ centered F m d = 1 := by
    rcases hc.incident.ternary h l with e|e|e <;> rcases hc.incident.ternary h m with f|f|f <;>
      first | exact .inl e | exact .inr f | exfalso;linarith
  rcases hr with e|e
  · obtain ⟨ex,ey⟩ := hc.other h hi hj hk hkx hky e
    linarith [hc.common h hi hj hne (ha.resolve_left ex) (hb.resolve_left ey)]
  obtain ⟨ex,ey⟩ := hc.other h hi hj hk hkx hky e
  linarith [hc.common h hi hj hne (ha.resolve_right ex) (hb.resolve_right ey)]

theorem forced : Forced D F I d i j := by
  obtain ⟨_,_,_,hx,hy⟩ := hc.selected
  constructor
  · rintro ⟨k,hf,ha⟩
    have hd := hc.common h hi hj hne (universal_apply (ha _ (by simp)) hx.1)
      (universal_apply (ha _ (by simp)) hy.1)
    linarith [hc.nonnegative hf]
  intro P hp hf h₁ h₂
  have hx' := h₁ _ (hx.mem h)
  have hy' := h₂ _ (hy.mem h)
  rcases hp with ⟨b,rfl⟩|⟨k,l,rfl⟩|⟨k,l,m,he⟩
  · have he (x i) (hx : x ∈ Lifts D I i) (hl : 1 ≤ position D b x) : position D b x = 1 := by
      obtain ⟨r,hr,rfl⟩ := hx
      rcases position_bit h.rows hr.1 b with e|e <;> linarith
    exact (hc.position_forbidden h hi hj hne (he _ _ hx.1 hx') (he _ _ hy.1 hy')).elim
  · have hk := hc.common h hi hj hne (diff_value h hx.1 hx').1 (diff_value h hy.1 hy').1
    have hg := hc.nonnegative hf
    rw [LinearMap.sub_apply] at hg
    exact ⟨k,l,rfl,hk,by linarith [abs_le.mp ((hc.incident.bound h.rows).hit l)]⟩
  exact (hc.not_sum h hi hj hne (show P = triple F k l m from he) hf hx' hy').elim

end Crossing

end GroupOptimization.TrimodularIP.Linkage

import TrimodularIP.Negative.Colors

/-!
# Lemma 9.2, Step 1

The induction uses smaller count ≤ k throughout. Only the representation
chosen by box duality matters for distinguishing the terms dropping
below the threshold. There is no need to partition by exact gain or count.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {P Q h : ι → ℤ} {B C : ℝ}

variable [Fintype (Dir V)] {k : ℕ} {w : Dir V → ℝ}

/-- A drop of either count equals the drop of the minimum, since the
signed difference stays fixed. -/
theorem Small.drop (ih : Small V h x k C) (hw : Fits x w)
    (hs : ∀ q, 0 < w q → live h q ∧ min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ ((k+1:ℕ) : ℤ))
    {P' Q' : ι → ℤ} (hr' : Rep V h P' Q')
    (he : ∀ y ∈ V, pay P' y - pay Q' y = pay P y - pay Q y) :
    pay P (load w) - pay P' (load w) ≤ ((k:ℝ)+1) * C := by
  let p := fun q : Dir V ↦ min (P' ⬝ᵥ q.vec) (Q' ⬝ᵥ q.vec) ≤ (k : ℤ)
  have hc : ∑ q, cut w p q ≤ C := ih _ _ hr' _ (hw.cut p) fun q hq ↦
    ⟨(hs q (cut_pos.mp hq).1).1,(cut_pos.mp hq).2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ k+1))
  rw [load_eval,load_eval,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  rcases (show 0 ≤ w q from hw.nn q).eq_or_lt with hz|hz
  · simp [cut,← hz]
  rw [pay_cast,pay_cast,← mul_sub]
  have he' := he _ q.mem
  simp only [pay_cast] at he'
  have hd : P' ⬝ᵥ q.vec - Q' ⬝ᵥ q.vec = P ⬝ᵥ q.vec - Q ⬝ᵥ q.vec := by
    exact_mod_cast he'
  have hm := (hs q hz).2
  by_cases hp : p q
  · rw [cut,ite_eq_left hp,mul_comm ((k:ℝ)+1)]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have hl := dotProduct_nonneg_of_nonneg hr'.left q.nn
    have hr := dotProduct_nonneg_of_nonneg hr'.right q.nn
    exact_mod_cast (show P ⬝ᵥ q.vec - P' ⬝ᵥ q.vec ≤ (k:ℤ) + 1 by omega)
  rw [cut,ite_eq_right hp,mul_zero]
  unfold p at hp
  exact mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr
    (by exact_mod_cast (show P ⬝ᵥ q.vec ≤ P' ⬝ᵥ q.vec by omega)))

/-- Sum the rare-color deficit and invoke the color inequality on the
positive half of the optimal box split. -/
theorem color_capacity (hv : UnitSpace V) (hr : Rep V h P Q)
    (ih : Small V h x k C) {U : ι → ℤ} (hu : 0 ≤ U)
    (hcolor : ∀ y ∈ V, 0 ≤ y → pay P y ≤ 4 * pay Q y + 3 * pay U y + factor * c y)
    (hprice : ∀ y, y ≤ x → c y ≤ B) :
    Cap x (fun q : Dir V ↦
      (live h q ∧ min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ ((k+1:ℕ) : ℤ)) ∧
      3 * (U ⬝ᵥ q.vec) + 1 ≤ P ⬝ᵥ q.vec) (4 * ((k:ℝ)+1) * C + factor * B) := by
  intro w hw hs
  have hsum : 3 * pay U (load w) + ∑ q, w q ≤ pay P (load w) := by
    rw [load_eval,load_eval,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rcases (show 0 ≤ w q from hw.nn q).eq_or_lt with hz|hz
    · simp [← hz]
    rw [pay_cast,pay_cast]
    have he : 3 * (↑(U ⬝ᵥ q.vec):ℝ) + 1 ≤ ↑(P ⬝ᵥ q.vec) := by
      exact_mod_cast (hs q hz).2
    linarith [mul_le_mul_of_nonneg_left he hz.le]
  obtain ⟨P',Q',v,u,hr',he,hv',_,hn,hun,hsum',hd⟩ :=
    improve hv hr (load_mem w) (load_nn hw.nn)
  have hdrop := ih.drop hw (fun q hq ↦ (hs q hq).1) hr' he
  have hle : v ≤ load w := hsum' ▸ le_add_of_nonneg_right hun
  have hp := mul_le_mul_of_nonneg_left (hprice v (hle.trans hw.le)) factor_pos.le
  have he' : pay P (load w) = pay P v + pay P u := by rw [← hsum',map_add]
  linarith [hcolor v hv' hn,pay_mono hu hle,pay_nn hr.left hun]

theorem Pure.one_side (hp : Pure V h x B) (hsw : ColoringSwitchMarks)
    (hv : UnitSpace V) (hx : 0 ≤ x) (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3)
    (ih : Small V h x k C) (hr : Rep V h P Q) :
    Cap x (fun q : Dir V ↦
      (live h q ∧ min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ ((k+1:ℕ) : ℤ)) ∧ live P q)
      (3 * (4 * ((k:ℝ)+1) * C + factor * B)) := by
  obtain ⟨b,hb',hcost,hprice⟩ := (hp P Q hr).price hx
  have hc : Price V (row b) := fun _ _ hy ↦ dotProduct_nonneg_of_nonneg hb' hy
  obtain ⟨U,hU,hcol,hrare⟩ := color_estimate hsw hv hb hr hc hprice
  have hcost' (y) (hy : y ≤ x) : row b y ≤ B :=
    (dotProduct_le_dotProduct_of_nonneg_left hy hb').trans hcost
  apply three _ _ (fun j ↦ color_capacity hv hr ih (hU j) (hcol j) hcost')
  intro q hq
  obtain ⟨j,hj⟩ := hrare q hq.2
  exact ⟨j,hq.1,hj⟩

/-- Uniform constants. The smaller count used later is at most 30. -/
def limit (B : ℝ) : ℕ → ℝ
  | 0 => B+B
  | k+1 => 6 * (4 * ((k:ℝ)+1) * limit B k + factor * B)

theorem Pure.induction (hp : Pure V h x B) (hsw : ColoringSwitchMarks)
    (hv : UnitSpace V) (hx : 0 ≤ x) (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3)
    (k : ℕ) : Small V h x k (limit B k) := by
  induction k with
  | zero => exact hp.base
  | succ k ih =>
    intro P Q hr
    have h1 := hp.one_side hsw hv hx hb ih hr
    have h2 := hp.one_side hsw hv hx hb ih hr.swap
    rw [limit, show (6:ℝ) = 3+3 by norm_num,add_mul]
    apply (h1.union h2).mono
    intro q hq
    by_cases hl : live P q
    · exact Or.inl ⟨hq,hl⟩
    refine Or.inr ⟨⟨hq.1,by rw [min_comm]; exact hq.2⟩,?_⟩
    have hh := hq.1
    have he := hr.eq_abs q.mem
    rw [abs_eq_abs] at he
    unfold live at *
    omega

end GroupOptimization.TrimodularIP.Negative

import TrimodularIP.Linkage.Parallel

/-! # Lemma 6.7(a), difference certificates and crossings -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


def Match (F : Matrix κ (Fin n) ℝ) (P : Form n) (d : Fin n → ℝ) :=
  ∃ k l, P = centered F k - centered F l ∧ centered F k d = -1 ∧ centered F l d = -1

theorem negative_ray (h : LocalData D F γ I) (hn : ¬ Free D I (centered F k)) :
    ∃ r, PositionRay D r ∧ realVec r ∈ kernel D I ∧ centered F k (realVec r) = -1 := by
  unfold Free at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  obtain ⟨m,q,w,hq,hw,_⟩ := rays_over h hx
  have hex : ∃ i, centered F k (realVec (q i)) < 0 := by
    by_contra! hh
    rw [← hw,map_sum] at he
    apply he.not_ge
    exact sum_nonneg fun i _ ↦ by rw [map_smul,smul_eq_mul];exact mul_nonneg (hq i).2.1.le (hh i)
  obtain ⟨i,hi⟩ := hex
  have hr := (hq i).1
  have hz := (ray_fiber h hr (empty_subset _)).mpr (subset_empty.mp (hq i).2.2)
  have hk : realVec (q i) ∈ kernel D I :=
    mem_kernel.mpr fun j hj ↦ by rw [hz.2 j hj];simp [bit]
  obtain ⟨z,hz⟩ := loose_integral h _ hk k
  have hb := abs_le.mp (h.rows.loose_le hr k)
  have he' : centered F k (realVec (q i)) = -(z:ℝ) := congrArg Neg.neg hz
  have hl : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have hu : z ≤ 1 := by exact_mod_cast (show (z:ℝ) ≤ 1 by linarith)
  exact ⟨_,hr,hk,by rw [he',show z = 1 by omega,Int.cast_one]⟩

theorem match_ray (h : LocalData D F γ I) (hs : ¬ Single D F I {i,j})
    (hf : Free D I (centered F k - centered F l))
    (hi : Lower D I (centered F k - centered F l) i 1)
    (hj : Lower D I (centered F k - centered F l) j 1) :
    ∃ r, PositionRay D r ∧ realVec r ∈ kernel D I ∧
      centered F k (realVec r) = -1 ∧ centered F l (realVec r) = -1 := by
  have hn : ¬ Free D I (centered F k) :=
    fun hk ↦ hs (single ⟨hk,diff_universal h hi⟩ ⟨hk,diff_universal h hj⟩)
  obtain ⟨r,hr,hk,he⟩ := negative_ray h hn
  have hge := hf (realVec r) ⟨hr.nonneg,fun i hi ↦ by rw [mem_kernel.mp hk i hi];simp [bit]⟩
  rw [LinearMap.sub_apply,he] at hge
  have hle : |centered F l (realVec r)| ≤ 1 := by
    change |-(F *ᵥ realVec r) l| ≤ _
    rw [abs_neg];exact h.rows.loose_le hr l
  exact ⟨r,hr,hk,he,by linarith [abs_le.mp hle]⟩

theorem match_crossing (h : LocalData D F γ I) (hn : NoTwo D I)
    (hi : i ∈ I) (hj : j ∈ I) (hf : Free D I P) (hp : P = centered F k - centered F l)
    (h₁ : Lower D I P i 1) (hy : y ∈ Lifts D I j) (h₂ : P y < 0)
    (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (hr₁ : centered F k (realVec r) = -1) (hr₂ : centered F l (realVec r) = -1) :
    ∃ u v, Crossing D F I i j u v (realVec r) := by
  have hy' : y ∈ fiber D I {j} := by
    obtain ⟨r,hy,rfl⟩ := hy
    exact lift_mem h hy
  have hne : i ≠ j := by rintro rfl;linarith [h₁ _ hy']
  obtain ⟨x,hx⟩ := best_exists h hf hi
  obtain ⟨c,hg,hc,hx',href⟩ := refineLift h hf hi hx
  obtain ⟨z,hz⟩ := best_exists h hc hj
  have hz' := href _ hj _ hz
  have hs : Pair D I P i j x z :=
    ⟨hx,hz',(Best.pair h hn hc hi hj hne hx' hz).corner hg
      (by rw [mulVec_add];exact add_nonneg (hx.mem h).1 (hz.mem h).1),
      Best.pair h hn hf hi hj hne hx hz'⟩
  have hxx := h₁ _ (hx.mem h)
  rw [hp] at hxx
  obtain ⟨h₃,h₄⟩ := diff_value h hx.1 hxx
  have hzz := (hz'.2 _ hy').trans_lt h₂
  rw [hp,LinearMap.sub_apply] at hzz
  have haz : centered F l z = 2/3 ∧ centered F k z = -1/3 := by
    rcases lift_value h hz.1 k with e|e <;> rcases lift_value h hz.1 l with f|f <;>
      constructor <;> linarith
  exact ⟨x,z,⟨c,hg,hc,hx',hz⟩,turn_pair_ray h hn hi hj hne hp hs h₃ h₄ haz.1 haz.2
    hr hk hr₁ hr₂,hr.nonneg,⟨k,h₃,haz.2,hr₁⟩,⟨l,haz.1,h₄,hr₂⟩⟩

end GroupOptimization.TrimodularIP.Linkage

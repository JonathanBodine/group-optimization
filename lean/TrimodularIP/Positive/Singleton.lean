import TrimodularIP.Positive.Chart

/-!
# Testing height-one tangent circuits in the physical slab
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}


theorem height_chart [Fintype ι] [Fintype κ] (h : MassData D F γ L z)
    (hv : Vertex D F v) (hl : L v < 1) (hg : gain F j v = 1) : Chart D F γ v 3 := by
  obtain ⟨p,hp⟩ := chart_exists h.rows hv (by
    rintro ⟨u,rfl,hu⟩
    exact (h.excluded u hv.1 hu).not_ge hl.le)
  rcases hp.prime with rfl|rfl
  · obtain ⟨k,hk⟩ := hp.grid (.inr j)
    rw [read_loose] at hk
    unfold gain at hg
    norm_num at hk
    have ha : (1:ℝ) < k := by linarith
    have hb : (k:ℝ) < 2 := by linarith
    have ha' : 1 < k := by exact_mod_cast ha
    have hb' : k < 2 := by exact_mod_cast hb
    omega
  · exact hp

variable [Fintype ι] [Fintype κ]

theorem Chart.one_bound (h : Chart D F γ v 3) {q : ι ⊕ κ → ℤ}
    (hq : Circuit (T D F v).range q) (hd : T D F v y = realVec q)
    (i : ι ⊕ κ) : |(stacked D F *ᵥ y) i| ≤ 1 := by
  have hb := h.bound q hq y hd i
  norm_num at hb
  exact hb

theorem Chart.full_step (h : Chart D F γ v 3) (hm : MassRows D F γ)
    {q : ι ⊕ κ → ℤ} (hq : Circuit (T D F v).range q)
    (hd : T D F v y = realVec q) (hn : 0 ≤ T D F v y)
    (hg : gain F j v = 1) (hy : gain F j y = 1) :
    ∃ u, realVec u = v+y ∧ InQ3 D F (realVec u) ∧ TargetResidue γ u := by
  have e : read D F v (.inr j) = 2/3 := by
    rw [read_loose]; unfold gain at hg; linarith
  obtain ⟨u,hu,ht⟩ := h.test y ⟨q,hd.symm⟩ (.inr j)
    (by rw [e]; norm_num) (by rw [e]; norm_num) ⟨1,by
      rw [read_add,e,Int.cast_one]
      change 2/3 + (F *ᵥ y) j = 1
      unfold gain at hy; linarith⟩
  refine ⟨u,hu,slab.mpr fun i ↦ ?_,ht⟩
  obtain ⟨a,ha⟩ := integral_read hm ht i
  rw [ha]
  rw [hu,read_add] at ha
  have hp := slab.mp h.feasible i
  have hb := abs_le.mp (h.one_bound hq hd i)
  have hi : 0 ≤ T D F v y i := hn i
  rw [T_eval,inward] at hi
  have h1 : (-1:ℝ) < a := by
    by_cases h0 : read D F v i = 0
    · simp [h0] at hi; linarith
    linarith [hp.1.lt_of_ne (Ne.symm h0)]
  have h2 : (a:ℝ) < 2 := by
    by_cases h0 : read D F v i = 1
    · simp [h0] at hi; linarith
    linarith [hp.2.lt_of_ne h0]
  have h1' : -1 < a := by exact_mod_cast h1
  have h2' : a < 2 := by exact_mod_cast h2
  exact_mod_cast (show 0 ≤ a ∧ a ≤ 1 by omega)


theorem Chart.loss_bound (h : Chart D F γ v 3) (hy : InQ3 D F (v+y))
    {ℓ : ι → ℝ} (hl : 0 ≤ ℓ) :
    ℓ ⬝ᵥ (realMat D *ᵥ (v+y)) ≤
      oldLoss D κ v ℓ ⬝ᵥ T D F v y + 3 * (ℓ ⬝ᵥ (realMat D *ᵥ v)) := by
  rw [old_eval,dotProduct,dotProduct,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · next e => simp [mulVec_add,e]
  · next e =>
    obtain ⟨a,ha⟩ := h.grid (.inl i)
    rw [read_old] at ha
    norm_num at ha
    have hpos : 0 < (realMat D *ᵥ v) i := lt_of_le_of_ne (h.feasible.1 i).1 (Ne.symm e)
    have h1 : (0:ℝ) < a := by linarith
    have h2 : 0 < a := by exact_mod_cast h1
    have h3 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have h4 := (hy.1 i).2
    have h5 := mul_le_mul_of_nonneg_left (show (realMat D *ᵥ (v+y)) i ≤
      3 * (realMat D *ᵥ v) i by linarith) (show 0 ≤ ℓ i from hl i)
    linarith

theorem Chart.singleton_price (h : Chart D F γ v 3) (hm : MassData D F γ L z)
    (hv : L v < 1/12) {ℓ : ι → ℝ} (hl : 0 ≤ ℓ)
    (he : ∀ x, ℓ ⬝ᵥ (realMat D *ᵥ x) = L x)
    {q : ι ⊕ κ → ℤ} (hq : Circuit (T D F v).range q)
    (hd : T D F v y = realVec q) (hn : 0 ≤ q)
    (hg : gain F j v = 1) (hy : gain F j y = 1) :
    1 < 2 * (oldLoss D κ v ℓ ⬝ᵥ realVec q) := by
  have hn' : 0 ≤ T D F v y := by
    rw [hd]
    intro i; change (0:ℝ) ≤ q i; exact_mod_cast (show 0 ≤ q i from hn i)
  obtain ⟨u,hu,hb,ht⟩ := h.full_step hm.rows hq hd hn' hg hy
  have hL := hm.excluded u hb ht
  rw [hu] at hL hb
  have H := h.loss_bound hb hl
  rw [he,he,hd] at H
  linarith

end GroupOptimization.TrimodularIP.Positive

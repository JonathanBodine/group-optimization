import TrimodularIP.Positive.Steps

/-!
# The exceptional height-two tangent step at the two-anchor vertex

At gain two, the opposite step lands in the target coset. This controls
every loose derivative, including rows oriented by their complements.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable [Fintype ι] [Fintype κ] {q : ι ⊕ κ → ℤ}

theorem Chart.backwards (h : Chart D F γ v 3) (hm : MassRows D F γ)
    (hd : T D F v y = realVec q) (hv : gain F j v = 1) (hy : gain F j y = 2)
    (i : ι ⊕ κ) : ∃ a : ℤ, read D F v i - (stacked D F *ᵥ y) i = a := by
  have hr : read D F v (.inr j) = 2/3 := by rw [read_loose];unfold gain at hv;linarith
  have ht : LatticeStep (T D F v (-y)) := ⟨-q,by rw [map_neg,hd];ext; simp⟩
  obtain ⟨u,hu,htr⟩ := h.test (-y) ht (.inr j) (by rw [hr];norm_num)
    (by rw [hr];norm_num) ⟨0,by
                           rw [read_add,hr,mulVec_neg,Pi.neg_apply,Int.cast_zero]
                           change 2/3 + -(F *ᵥ y) j = 0
                           unfold gain at hy
                           linarith⟩
  obtain ⟨a,ha⟩ := integral_read hm htr i
  rw [hu,← sub_eq_add_neg,read_sub] at ha
  exact ⟨a,ha⟩

theorem Chart.loose_change (h : Chart D F γ v 3) (hm : MassRows D F γ)
    (hq : Circuit (T D F v).range q) (hd : T D F v y = realVec q)
    (hv : gain F j v = 1) (hy : gain F j y = 2)
    (i : ι ⊕ κ) (h₀ : 0 < read D F v i) (h₁ : read D F v i < 1) :
    (stacked D F *ᵥ y) i = read D F v i ∨ (stacked D F *ᵥ y) i = read D F v i - 1 := by
  obtain ⟨a,ha⟩ := h.backwards hm hd hv hy i
  have hb := abs_le.mp (h.one_bound hq hd i)
  have h0 : -1 < a := by exact_mod_cast (show (-1:ℝ) < a by linarith)
  have h1 : a < 2 := by exact_mod_cast (show (a:ℝ) < 2 by linarith)
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> norm_num at ha
  · left;linarith
  · right;linarith

theorem Chart.half (h : Chart D F γ v 3) (hm : MassRows D F γ)
    (hq : Circuit (T D F v).range q) (hd : T D F v y = realVec q) (hn : 0 ≤ q)
    (hv : gain F j v = 1) (hy : gain F j y = 2) :
    InQ3 D F (v + (1/2:ℝ) • y) := by
  apply slab.mpr
  intro i
  rw [read_add,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have ht : 0 ≤ T D F v y i := by
    rw [hd]; change (0:ℝ) ≤ q i; exact_mod_cast (show 0 ≤ q i from hn i)
  have hb := abs_le.mp (h.one_bound hq hd i)
  rw [T_eval] at ht
  obtain ⟨h₀,h₁⟩ := slab.mp h.feasible i
  rcases h₀.eq_or_lt with e|e
  · rw [← e,show inward 0 = 1 by simp [inward]] at ht
    constructor <;> linarith
  rcases h₁.eq_or_lt with e'|e'
  · rw [e',show inward 1 = -1 by norm_num [inward]] at ht
    constructor <;> linarith
  obtain ⟨a,ha⟩ := h.grid i
  norm_num at ha
  have ha₀ : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have ha₁ : a < 3 := by exact_mod_cast (show (a:ℝ) < 3 by linarith)
  have hL : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hU : (a:ℝ) ≤ 2 := by exact_mod_cast (show a ≤ 2 by omega)
  rcases h.loose_change hm hq hd hv hy i e e' with h'|h' <;> constructor <;> linarith

end GroupOptimization.TrimodularIP.Positive

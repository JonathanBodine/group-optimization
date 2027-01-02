import TrimodularIP.Sites.AnchorResidue

/-! # Full and half steps from the anchor chart

The argument is the general-height variant of Positive.Singleton and
Positive.Half. The lattice test uses the site sum here, with no
hypothesis about the gain of an original loose row.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

theorem wt_plus (h : LocalData D F γ I) (hc : Chart D F γ v 3)
    (hw : wt D I v = 1) (hd : LatticeStep (T D F v d))
    {k : ℤ} (hk : wt D I d = 3*(k:ℝ)+1) :
    ∃ u, realVec u = v+d ∧ TargetResidue γ u := by
  obtain ⟨a,s,ha⟩ := oriented_exists h hc hw
  obtain ⟨t,ht⟩ := step_character h hc hw ha hd
  exact step_plus hc ha hd (k := t-k) (by push_cast;linarith)

theorem forbidden (H : LocalData D F γ I) (hex : Excludes D F γ)
    (h : Chart D F γ v 3) (hw : wt D I v = 1)
    (hq : Circuit (T D F v).range z) (hd : T D F v y = realVec z) (hn : 0 ≤ T D F v y)
    (k : ℤ) : wt D I y ≠ 3*(k:ℝ)+1 := by
  intro hk
  obtain ⟨u,hu,ht⟩ := wt_plus H h hw ⟨_,hd.symm⟩ hk
  refine hex u (slab.mpr fun i ↦ ?_) ht
  obtain ⟨a,ha⟩ := integral_read H.rows ht i
  rw [ha]
  rw [hu,Positive.read_add] at ha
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

theorem backward (H : LocalData D F γ I) (h : Chart D F γ v 3)
    (hw : wt D I v = 1) (hq : Circuit (T D F v).range z) (hd : T D F v y = realVec z)
    (hy : wt D I y = 2) (i : ι ⊕ κ) (h₀ : 0 < read D F v i) (h₁ : read D F v i < 1) :
    (stacked D F *ᵥ y) i = read D F v i ∨ (stacked D F *ᵥ y) i = read D F v i - 1 := by
  have hn : LatticeStep (T D F v (-y)) := ⟨-z,by rw [map_neg,hd];ext;simp⟩
  obtain ⟨u,hu,ht⟩ := wt_plus H h hw hn (k := -1) (by rw [map_neg,hy];norm_num)
  obtain ⟨a,ha⟩ := integral_read H.rows ht i
  rw [hu,← sub_eq_add_neg,Positive.read_sub] at ha
  have hb := abs_le.mp (h.one_bound hq hd i)
  have h0 : -1 < a := by exact_mod_cast (show (-1:ℝ) < a by linarith)
  have h1 : a < 2 := by exact_mod_cast (show (a:ℝ) < 2 by linarith)
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> norm_num at ha
  · left;linarith
  · right;linarith

theorem half (H : LocalData D F γ I) (h : Chart D F γ v 3)
    (hw : wt D I v = 1) (hq : Circuit (T D F v).range z)
    (hd : T D F v y = realVec z) (hn : 0 ≤ z) (hy : wt D I y = 2) :
    InQ3 D F (v + (1/2:ℝ) • y) := by
  apply slab.mpr
  intro i
  rw [Positive.read_add,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have ht : 0 ≤ T D F v y i := by
    rw [hd]; change (0:ℝ) ≤ z i; exact_mod_cast (show 0 ≤ z i from hn i)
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
  rcases backward H h hw hq hd hy i e e' with h'|h' <;> constructor <;> linarith

end Projection
end GroupOptimization.TrimodularIP.Sites

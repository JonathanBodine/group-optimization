import TrimodularIP.Rounding.Truncate

/-! # Reserve and newly expensive entries in Lemma 8.9 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ}

/-- The running vector less the part carried by the list. -/
def reserve (d : ℝ) (s : Rays n) (w : Fin n → ℝ) := w - d • totalVec s

namespace System

variable (X : System ι κ n)

/-- Count only the positive-height expensive entries, with multiplicity. -/
def expensive (u : Rays n) :=
  u.filter fun r ↦ X.H (realVec r) = X.q ∧ X.ε < X.L (realVec r)

variable {X} {s t u : Rays n} {d T E : ℝ} {w : Fin n → ℝ}

/-- The height counts all retained and newly expensive rays, ignoring
neutral summands. -/
theorem output_height (hu : ∀ r ∈ u, X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q) :
    X.H (totalVec u) = X.q * ((X.keep u).card + ((X.expensive u).card : ℝ)) := by
  induction u using Multiset.induction_on with
  | empty => simp [keep,expensive]
  | cons r u ih =>
    have hi := ih fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy)
    rw [totalVec_cons,map_add,hi]
    rcases hu r (Multiset.mem_cons_self _ _) with he|he
    · have hq : (0 : ℝ) ≠ X.q := ne_of_lt (zero_lt_one.trans_le X.height)
      simp [keep,expensive,he,hq]
    rcases le_or_gt (X.L (realVec r)) X.ε with h|h
    · simp [keep,expensive,he,h,h.not_gt]
      ring
    · simp [keep,expensive,he,h,h.not_ge]
      ring

/-- The increase in reserve loss covers every newly expensive ray. -/
theorem expensive_loss
    (hu : ∀ r ∈ u, PositionRay X.D r ∧
      (X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q)) :
    X.ε * (X.expensive u).card ≤ X.L (totalVec u) - X.L (totalVec (X.keep u)) := by
  have h := (X.keep_bounds hu).2
  rw [output_height (X := X) (fun r hr ↦ (hu r hr).2)] at h
  unfold credit at h
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le X.height)
  linarith only [h]

theorem Stage.reserve_bounds (h : X.Stage T d s w E) (hd : 0 < d) :
    0 ≤ X.L (reserve d s w) ∧ X.L (reserve d s w) ≤ X.L w := by
  unfold reserve
  rw [map_sub]
  refine ⟨sub_nonneg.mpr (X.price.mono h.below),sub_le_self _ ?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg hd.le (X.price _ h.ok.sum.1)

/-- The transfer at a cap can only increase reserve loss. -/
theorem trim_loss (hs : X.ListOK s) (ht : t ≤ s) (hd : 0 < d) :
    X.L (reserve d s w) ≤ X.L (reserve d t w) := by
  have hh := X.price.mono (positionRaySum_le hs.rays ht)
  simp only [reserve,map_sub,map_smul,smul_eq_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hh hd.le) _

/-- Combine the transfer at the start of the scale with the actual
decomposition of the rounded outputs of that scale. -/
theorem reserve_step (hs : X.ListOK s) (ht : t ≤ s) (hd : 0 < d)
    (hu : ∀ r ∈ u, PositionRay X.D r ∧
      (X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q)) :
    X.L (reserve d s w) + X.ε * (2 * d * (X.expensive u).card) ≤
      X.L (reserve (2*d) (X.keep u) (w + d • ((2 : ℝ) • totalVec u - totalVec t))) := by
  apply le_trans (add_le_add_left (trim_loss (w := w) hs ht hd) _)
  simp only [reserve,map_sub,map_add,map_smul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (expensive_loss hu) hd.le]

/-- Before the newly expensive entries are removed, the weighted change in
positive-height counts is bounded by the row discrepancy. For one batch
the error parameter is one. -/
theorem Pass.output_change {v : Fin n → ℝ} (h : X.Pass s t v E) (hs : X.ListOK s)
    (hd : 0 < d) (hv : v = (2 : ℝ) • totalVec u)
    (hu : ∀ r ∈ u, X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q) :
    |2 * d * ((X.keep u).card + ((X.expensive u).card : ℝ)) - d * s.card| ≤ 36 * d * E := by
  obtain ⟨i,a,ha,he⟩ := X.row
  have hbound : |X.H (v - totalVec s)| ≤ 36 * E := by
    rw [he,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg ((stacked X.D X.F *ᵥ
      (v - totalVec s)) i)),h.rows i]
  rw [map_sub,hv,map_smul,smul_eq_mul,output_height hu,hs.sum.2.2] at hbound
  generalize ((X.keep u).card : ℝ) + (X.expensive u).card = k at *
  have hh : |X.q * (2*k - s.card)| ≤ 36 * E := by
    convert hbound using 2
    ring
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le X.height)] at hh
  have hh' := (le_mul_of_one_le_left (abs_nonneg _) X.height).trans hh
  rw [show 2*d*k - d*s.card = d * (2*k - s.card) by ring,abs_mul,abs_of_pos hd]
  linarith only [mul_le_mul_of_nonneg_left hh' hd.le]

end System
end GroupOptimization.TrimodularIP.Batching

import TrimodularIP.Rounding.Doubling

/-! # Capping the next list at the dyadic target of Lemma 8.9 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} {T d E : ℝ}

/-- At each scale the power-of-two target is an integer number of entries. -/
theorem scale_capacity (a k : ℕ) :
    scale ((2 : ℝ)^a) k * ((2^(2*a+k) : ℕ) : ℝ) = (2 : ℝ)^a := by
  unfold scale
  push_cast
  rw [pow_add,mul_comm 2 a,pow_mul]
  field_simp

/-- Keep a submultiset of the desired size, counting repetitions. -/
theorem take_entries (s : Rays n) (N : ℕ) :
    ∃ t ≤ s, t.card = min N s.card := by
  induction s using Multiset.induction_on generalizing N with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | cons x s ih =>
    cases N with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ N =>
      obtain ⟨t,ht,he⟩ := ih N
      exact ⟨x ::ₘ t,Multiset.cons_le_cons _ ht,by simp only [Multiset.card_cons,he]; omega⟩

namespace System

variable {X : System ι κ n} {s : Rays n} {w : Fin n → ℝ}

/-- Increase the error allowance without changing the list or reserve. -/
theorem Stage.relax (h : X.Stage T d s w E) {F : ℝ} (he : E ≤ F) :
    X.Stage T d s w F where
  ok := h.ok
  below := h.below
  loss := h.loss
  rows i := by linarith [h.rows i]
  upper := by linarith [h.upper]
  lower := by linarith [h.lower,mul_le_mul_of_nonneg_left he X.threshold_pos.le]

/-- Move any excess entries to the reserve. The total vector and its loss
do not change. When truncating, the retained weight is T and the retained
loss is at most two, so the credit lower bound holds afresh. -/
theorem Stage.truncate (h : X.Stage T d s w E) (hd : 0 < d) (he' : 0 ≤ E) {N : ℕ}
    (hcap : d * N = T) :
    ∃ t ≤ s, t.card = min N s.card ∧ X.Stage T d t w E ∧ d * t.card ≤ T := by
  by_cases hs : s.card ≤ N
  · exact ⟨s,le_rfl,(min_eq_right hs).symm,h,
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hd.le).trans_eq hcap⟩
  obtain ⟨t,ht,he⟩ := take_entries s N
  have hw : d * t.card = T := by rw [he,min_eq_left (le_of_not_ge hs),hcap]
  have hbelow : realMat X.D *ᵥ (d • totalVec t) ≤ realMat X.D *ᵥ w := by
    apply le_trans _ h.below
    rw [mulVec_smul,mulVec_smul]
    exact smul_le_smul_of_nonneg_left (positionRaySum_le h.ok.rays ht) hd.le
  refine ⟨t,ht,he,⟨h.ok.subset ht,hbelow,h.loss,h.rows,?_,?_⟩,hw.le⟩
  · linarith
  · have hL := (X.price.mono hbelow).trans h.loss
    rw [map_smul,smul_eq_mul] at hL
    unfold credit
    have hh := congrArg (fun r ↦ X.ε * r) hw
    linarith [X.threshold_pos,mul_nonneg X.threshold_pos.le he']

end System
end GroupOptimization.TrimodularIP.Batching

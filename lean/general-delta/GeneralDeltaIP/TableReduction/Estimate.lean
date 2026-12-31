import GeneralDeltaIP.TableReduction.Loads

/-! # Passing an estimate on the quotient back to the binary devices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Localize

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] {a m J : ℕ}
variable {P : Devices I a G} (F : Reduction P m J)
  {d : StarRefinement.Display a} {q p L b : ℕ}

theorem estimate (card : Fintype.card G ≤ q)
    (h : (reduced F).Estimate d p (roots.card * L) b) :
    P.Estimate d p m L (b + q * 2^q * (roots.card * L)) := by
  intro H _ z τ w ok small marked nn low
  have cap := low_total F z τ w ok small nn low
  let T := univ.filter fun x ↦ Keep F (z x)
  choose u allow val using fun (x : T) i ↦
    retain (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i)
      ((ok x.val).2 i) (small x.val i) ((mem_filter.mp x.property).2 i)
  have kept : (∑ x ∈ T, w x) ≤ (b : ℝ) := by
    rw [← sum_attach T w]
    refine h (fun x : T ↦ z x.val) u (fun x ↦ w x.val)
      (fun x ↦ (ok x.val).1) allow ?_ (fun x ↦ nn x.val) ?_
    · intro x
      simpa only [val] using marked x.val
    intro i
    let c x := if P.read (z x) i ∈ (F.motion i).space then (0 : ℝ) else w x
    change ∑ x ∈ T.attach, c x.val ≤ _
    rw [sum_attach]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (by
      intro x _ _
      unfold c
      split <;> simp [nn])).trans (cap i)
  have size := F.size.trans (Nat.mul_le_mul card (Nat.pow_le_pow_right (by decide : 0 < 2) card))
  rw [← sum_filter_add_sum_filter_not univ (fun x ↦ Keep F (z x)) w, Nat.cast_add]
  exact add_le_add kept ((missed F z w nn cap).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ size)))

end GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

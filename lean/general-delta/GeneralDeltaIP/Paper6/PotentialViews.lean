import GeneralDeltaChallenges.Paper6Views
import GeneralDeltaIP.Paper6.PotentialLayers

/-! # Counting levels that can affect a table key -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ}

theorem layerValue (x t : Fin n → ℤ) (r : ℕ) (i : Site n) :
    value (layer x t r) i = hop (2 * value x i - value t i) r := by
  cases i with
  | none =>
    simp [value,hop]
    omega
  | some i =>
    simp only [value,atLit,act,layer]
    split
    · rfl
    rw [show 2 * -x i.1 - -t i.1 = -(2*x i.1-t i.1) by ring]
    unfold hop
    split_ifs <;> omega

theorem movesValue (x t : Fin n → ℤ) (S : Finset ℕ) (i : Site n) :
    value (moves x t S) i = ∑ r ∈ S, value (layer x t r) i := by
  simp_rw [layerValue]
  cases i with
  | none => simp only [value,mul_zero,sub_self]; exact (takeZero S).symm
  | some i => exact moves_lit _ _ _ i

theorem value_sub (x y : Fin n → ℤ) (i : Site n) :
    value (x-y) i = value x i - value y i := by
  cases i
  · simp [value]
  simp only [value,atLit,act,Pi.sub_apply]
  split <;> ring

theorem delta (p : Reading n) (x t : Fin n → ℤ) (S : Finset ℕ) :
    diff p x - diff p (x-moves x t S) = ∑ r ∈ S, diff p (layer x t r) := by
  simp only [diff,value_sub,movesValue,sum_sub_distrib]
  ring

theorem variation (p : Reading n) (x t : Fin n → ℤ) (S : Finset ℕ) :
    (∑ r ∈ S, |diff p (layer x t r)|) = |diff p x - diff p (x-moves x t S)| := by
  rw [delta]
  rcases le_total (2*value x p.2-value t p.2) (2*value x p.1-value t p.1) with h|h
  · have nn (r) : 0 ≤ diff p (layer x t r) := by
      rw [diff,layerValue,layerValue]
      exact sub_nonneg.mpr (hopMono h r)
    rw [abs_of_nonneg (sum_nonneg fun r _ ↦ nn r)]
    exact sum_congr rfl fun i _ ↦ abs_of_nonneg (nn i)
  have nn (r) : diff p (layer x t r) ≤ 0 := by
    rw [diff,layerValue,layerValue]
    exact sub_nonpos.mpr (hopMono h r)
  rw [abs_of_nonpos (sum_nonpos fun r _ ↦ nn r),← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ abs_of_nonpos (nn i)

variable {I : Type} [Fintype I] {B : ℕ}

def Short (C : Stable.Box.System (Fin n)) (R : I → Reading n) (B : ℕ) : Prop :=
  ∀ x y, holds C x → holds C y → (∑ i, |diff (R i) x - diff (R i) y|) ≤ B

theorem changed {C : Stable.Box.System (Fin n)} {R : I → Reading n} (h : Short C R B)
    (x t : Fin n → ℤ) (S : Finset ℕ) (hx : holds C x) (hy : holds C (x - moves x t S)) :
    ∃ A ⊆ S, (S \ A).card ≤ B ∧
      ∀ T ⊆ A, ∀ i, diff (R i) (x-moves x t T) = diff (R i) x := by
  let P := fun r ↦ ∀ i, diff (R i) (layer x t r) = 0
  let A := S.filter P
  refine ⟨A,filter_subset _ _,?_,?_⟩
  · have le := h x _ hx hy
    simp_rw [← variation] at le
    rw [sum_comm] at le
    suffices ((S \ A).card : ℤ) ≤ B by exact_mod_cast this
    refine le_trans ?_ le
    have nn (r : ℕ) : 0 ≤ ∑ i, |diff (R i) (layer x t r)| := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S \ A ⊆ S from sdiff_subset) fun r _ _ ↦ nn r)
    rw [← show (∑ _ ∈ S \ A, (1:ℤ)) = ((S \ A).card : ℤ) by simp]
    refine sum_le_sum fun r hr ↦ ?_
    have bad : ¬P r := fun hp ↦ (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hp⟩)
    obtain ⟨i,ne⟩ := not_forall.mp bad
    have a : 0 < |diff (R i) (layer x t r)| := abs_pos.mpr ne
    exact le_trans (by omega : 1 ≤ |diff (R i) (layer x t r)|)
      (single_le_sum (f := fun j ↦ |diff (R j) (layer x t r)|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))
  intro T sub i
  symm
  apply sub_eq_zero.mp
  rw [delta]
  exact sum_eq_zero fun r hr ↦ (mem_filter.mp (sub hr)).2 i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

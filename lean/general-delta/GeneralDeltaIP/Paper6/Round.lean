import GeneralDeltaIP.Paper6.Slots
import GeneralDeltaIP.Paper6.ResidualCode
import GeneralDeltaIP.Paper6.Exchange

/-! # Correctness of the constructive whole-copy removal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Distance
open Finset
open scoped Classical
open private conforms_sum from GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements

variable {m n k Δ : ℕ} {G : Type} [AddCommGroup G]

def combine (V : Mat ℤ n n) (c t : Vec ℤ n) : Vec ℤ n :=
  ∑ j, (c j - t j) • V j

theorem combine_matrix (V : Mat ℤ n n) (c t : Vec ℤ n) :
    combine V c t = Vᵀ *ᵥ (c-t) := by
  ext i
  simp [combine,Finset.sum_apply,mulVec,dotProduct,mul_comm]

theorem remainderBound {a : Fin n → ℝ} {t c : Vec ℤ n} {q : ℕ}
    (hn : 0 < n) (hc : ∀ j, a j < (c j : ℝ)+1)
    (ht : (∑ j, t j) < (q : ℤ)) :
    (∑ j, (a j - ((c j - t j : ℤ) : ℝ))) < ((n + q - 1 : ℕ) : ℝ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h : (∑ j, (a j - ((c j - t j : ℤ) : ℝ))) < ∑ j, (1+(t j : ℝ)) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro j _
    rw [Int.cast_sub]
    linarith [hc j]
  apply h.trans_le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Int.cast_sum]
  have u : (n : ℤ) + (∑ j, t j) ≤ (↑(n+q-1 : ℕ) : ℤ) := by omega
  exact_mod_cast u

theorem round [Finite G] (e : Fin k ≃ G) (P : Vec ℤ n →+ Vec ℝ m) (φ : Vec ℤ n →+ G)
    (V : Mat ℤ n n) (c : Vec ℤ n) (a : Fin n → ℝ) (x : Vec ℝ m)
    (hn : 0 < n) (hΔ : 0 < Δ)
    (hv : ∀ j, Conforms (P (V j)) x)
    (hb : ∀ j i, |P (V j) i| ≤ (Δ : ℝ))
    (hc : ∀ j, 0 ≤ c j ∧ (c j : ℝ) ≤ a j ∧ a j < (c j : ℝ)+1)
    (he : ∑ j, a j • P (V j) = x) :
    let t := Prune.retain k c (fun j ↦ φ (V j))
    let y := combine V c t
    φ y = 0 ∧ Conforms (P y) x ∧ Conforms (x - P y) x ∧
      ∀ i, |(x - P y) i| < ((n + Nat.card φ.range - 1 : ℕ) : ℝ) * Δ := by
  let t := Prune.retain k c (fun j ↦ φ (V j))
  obtain ⟨ht,hs,hl⟩ := Prune.retain_ok e c (fun j ↦ (hc j).1)
    (fun j ↦ φ (V j)) φ.range (fun _ ↦ ⟨_,rfl⟩)
  let r := fun j ↦ a j - ((c j - t j : ℤ) : ℝ)
  have pos (j) : 0 ≤ r j := by
    unfold r
    rw [Int.cast_sub]
    have d : 0 ≤ (t j : ℝ) := by exact_mod_cast (ht j).1
    linarith [(hc j).2.1]
  have hp : P (combine V c t) = ∑ j, ((c j - t j : ℤ) : ℝ) • P (V j) := by
    rw [combine,map_sum]
    simp only [map_zsmul,Int.cast_smul_eq_zsmul]
  have hr : x - P (combine V c t) = ∑ j, r j • P (V j) := by
    rw [hp,← he,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
  refine ⟨?_,?_,?_,fun i ↦ ?_⟩
  · change φ (combine V c t) = 0
    rw [combine,map_sum]
    simp only [map_zsmul]
    simp only [sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr hl.symm
  · rw [hp]
    exact conforms_sum _ fun j ↦ (hv j).scale (by exact_mod_cast sub_nonneg.mpr (ht j).2)
  · rw [hr]
    exact conforms_sum _ fun j ↦ (hv j).scale (pos j)
  rw [hr,Finset.sum_apply]
  have h (j) : |(r j • P (V j)) i| ≤ r j * (Δ : ℝ) := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (pos j)]
    exact mul_le_mul_of_nonneg_left (hb j i) (pos j)
  apply lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ h j))
  rw [← sum_mul]
  exact mul_lt_mul_of_pos_right (remainderBound hn (fun j ↦ (hc j).2.2) hs)
    (by exact_mod_cast hΔ)

variable {A : Mat ℤ m n} (C : Covering A Δ) (x : State n)

theorem counts_spec (j : Fin n) :
    0 ≤ counts C x j ∧ (counts C x j : ℝ) ≤ scale C x j.val ∧
      scale C x j.val < (counts C x j : ℝ)+1 := by
  unfold counts scale
  obtain ⟨p,q⟩ := pairSigns C x j.val
  have r : 0 < ((pair C x j.val).2 : ℝ) := by exact_mod_cast q
  refine ⟨Int.ediv_nonneg p q.le,(le_div_iff₀ r).mpr ?_,(div_lt_iff₀ r).mpr ?_⟩
  · exact_mod_cast (Int.le_ediv_iff_mul_le q).mp (le_refl _)
  norm_cast
  exact lt_of_not_ge fun h ↦ (by have := (Int.le_ediv_iff_mul_le q).mpr h; omega)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

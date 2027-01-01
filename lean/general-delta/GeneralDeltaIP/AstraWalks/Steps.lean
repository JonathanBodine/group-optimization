import GeneralDeltaIP.AstraWalks.Improve
import GeneralDeltaIP.AstraWalks.Digits

/-! # Bounding all steepest trajectories via separated gaps

Take the observed endpoint as comparator. Each sampled gap is the cost
of a binary toggle from that endpoint. Too many separated gaps would
encode more strings than the possible sums of binary vectors allow.
-/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Paper.S6.Shore
open Moves
open private halve from GeneralDeltaIP.FlowMoves.Iterate

theorem improvementCount : ImprovementCount := by
  intro n m f c y t start step
  have valid (i : ℕ) (hi : i ≤ t) : bits (y i) ∧ flux f (y i) = flux f (y 0) := by
    induction i with
    | zero => exact ⟨start,rfl⟩
    | succ i ih =>
      obtain ⟨b,eq⟩ := ih (by omega)
      obtain ⟨z,h,e⟩ := step i hi
      rw [e]
      refine ⟨toggle_bits _ _ h.1,?_⟩
      change flux f (toggle (y i) z) = _
      rw [Moves.flux_add _ _ _ b]
      exact (congrArg (flux f (y i) + ·) h.2.1).trans ((add_zero _).trans eq)
  let g (i : ℕ) := c ⬝ᵥ y (min i t) - c ⬝ᵥ y t
  have strict (i : ℕ) (hi : i < t) : g (i+1) < g i := by
    obtain ⟨z,h,e⟩ := step i hi
    simp only [g,min_eq_left hi.le,min_eq_left (show i+1 ≤ t from hi),e]
    apply sub_lt_sub_right
    have b := (valid i hi.le).1
    exact (Moves.cost_add c (y i) z b).trans_lt (add_lt_of_neg_right _ h.2.2.1)
  have mono : Antitone g := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases h : i < t
    · exact (strict i h).le
    simp [g,min_eq_right (show t ≤ i by omega),min_eq_right (show t ≤ i+1 by omega)]
  have pos (i : ℕ) (hi : i < t) : 0 < g i := by
    have := mono (show i+1 ≤ t from hi)
    have gt : g t = 0 := by simp [g]
    exact lt_of_le_of_lt (gt ▸ this) (strict i hi)
  have dec (i : ℕ) : g i ≤ (m : ℤ) * (g i - g (i+1)) := by
    by_cases hi : i < t
    · obtain ⟨z,h,e⟩ := step i hi
      obtain ⟨bx,ex⟩ := valid i hi.le
      obtain ⟨by',ey⟩ := valid t le_rfl
      simp only [g,min_eq_left hi.le,min_eq_left (show i+1 ≤ t from hi),e,sub_sub_sub_cancel_right]
      exact h.gap bx by' (ey.trans ex.symm)
    simp [g,min_eq_right (show t ≤ i by omega),min_eq_right (show t ≤ i+1 by omega)]
  constructor
  · intro sm
    by_contra! bad
    have b := mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ 1 by omega) (sub_nonneg.mpr (mono (Nat.zero_le 1)))
    linarith [dec 0,pos 1 bad]
  intro hm
  by_contra! long
  let atTime (i : ℕ) := (m+1) * m^2 * i
  have room (i : ℕ) (hi : i < m+1) : atTime i < t := by
    calc
      _ ≤ (m+1)*m^2*m := Nat.mul_le_mul_left _ (by omega)
      _ = m^3*(m+1) := by ring
      _ < 2*m^3*(m+1) := by rw [mul_assoc]; exact lt_mul_of_one_lt_left (by positivity) (by omega)
      _ ≤ _ := long
  have decay (a k : ℕ) (le : a + (m+1)*k < t) :
      (2 : ℤ)^k * g (a + (m+1)*k) ≤ g a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at le ⊢
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (halve mono dec _ (pos _ le)) (by positivity)).trans (ih (by omega))
  let v (i : Fin (m+1)) := toggle (y t) (y (atTime i))
  refine fewScales hm v (cost c (y t))
    (fun i ↦ toggle_bits _ _ (valid _ (room i i.isLt).le).1) (fun i ↦ g (atTime i))
      ?_ (fun i hi ↦ pos _ (room _ hi)) ?_
  · intro i
    obtain ⟨bx,ex⟩ := valid t le_rfl
    obtain ⟨by',ey⟩ := valid _ (room i i.isLt).le
    unfold g
    rw [min_eq_left (room i i.isLt).le]
    exact (alternative f c bx by' (ey.trans ex.symm)).2.2.symm
  intro i hi
  have eq : atTime (i+1) = atTime i + (m+1)*m^2 := Nat.mul_succ _ i
  have := room _ hi
  rw [eq] at this ⊢
  exact decay _ _ this

end GroupOptimization.GeneralDeltaIP.AstraWalks

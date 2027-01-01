import GeneralDeltaIP.Paper6.PotentialLayers

/-! # Moving any subset preserves feasibility and does not decrease profit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ} {C : Stable.Box.System (Fin n)} {w t x : Fin n → ℤ}

def Twice (C : Stable.Box.System (Fin n)) (t : Fin n → ℤ) :=
  (∀ i, atLit t i ≤ 2 * C.upper i) ∧
  ∀ i j, edge C i j → atLit t i + atLit t j ≤ 2 * C.bound i j

def Center (C : Stable.Box.System (Fin n)) (w t : Fin n → ℤ) :=
  Twice C t ∧ ∀ u, Twice C u → w ⬝ᵥ u ≤ w ⬝ᵥ t

def full (C : Stable.Box.System (Fin n)) (_i : Literal (Fin n)) := 2 * (C.k : ℤ)

theorem gridView (y : Fin n → ℤ) (i : Literal (Fin n)) :
    atLit (grid y) i = ((atLit y i : ℤ) : ℚ) / 2 := by
  unfold grid atLit act
  split <;> simp [neg_div]

theorem gridRegion (C : Stable.Box.System (Fin n)) (t : Fin n → ℤ) :
    region C (full C) (grid t) ↔ Twice C t := by
  constructor
  · rintro ⟨a,b,_⟩
    refine ⟨fun i ↦ ?_,fun i j e ↦ ?_⟩
    · have h := a i
      rw [gridView,div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm] at h
      exact_mod_cast h
    have h := b i j e
    rw [gridView,gridView,← add_div,div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm] at h
    exact_mod_cast h
  rintro ⟨a,b⟩
  refine ⟨fun i ↦ ?_,fun i j e ↦ ?_,fun i ↦ ?_⟩
  · rw [gridView,div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm]
    exact_mod_cast a i
  · rw [gridView,gridView,← add_div,div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm]
    exact_mod_cast b i j e
  rw [gridView,full,mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
  exact_mod_cast (a i).trans (mul_le_mul_of_nonneg_left (C.box i) (by norm_num : (0:ℤ) ≤ 2))

theorem bounded (h : Twice C t) : restricts C.k t := by
  intro i
  have bound (v : Literal (Fin n)) : atLit t v ≤ 2 * (C.k : ℤ) :=
    (h.1 v).trans (mul_le_mul_of_nonneg_left (C.box v) (by norm_num))
  exact abs_le.mpr ⟨neg_le.mp (bound (i,false)),bound (i,true)⟩

theorem centerOf (h : best C (full C) (tilt C.k w) (grid t)) : Center C w t := by
  have ht := (gridRegion _ _).mp h.1
  refine ⟨ht,fun u hu ↦ le_of_not_gt fun gt ↦ ?_⟩
  have le := h.2 _ ((gridRegion _ _).mpr hu)
  have eq (y : Fin n → ℤ) : profit (tilt C.k w) (grid y) = (tilt C.k w ⬝ᵥ y : ℤ) / (2:ℚ) := by
    simp [profit,grid,dotProduct,← mul_div_assoc,← Finset.sum_div]
  rw [eq,eq,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 2),Int.cast_le] at le
  exact le.not_gt ((gridDigits C.k w).2 _ _ (bounded ht) (bounded hu) gt)

theorem atSub (x y : Fin n → ℤ) (i : Literal (Fin n)) :
    atLit (x-y) i = atLit x i - atLit y i := by
  unfold atLit act
  split <;> simp
  ring

theorem atAdd (x y : Fin n → ℤ) (i : Literal (Fin n)) :
    atLit (x+y) i = atLit x i + atLit y i := by
  unfold atLit act
  split <;> simp [add_comm]

theorem shift (hx : holds C x) (ht : Center C w t) (S : Finset ℕ) :
    holds C (x-moves x t S) ∧ w ⬝ᵥ x ≤ w ⬝ᵥ (x-moves x t S) := by
  have h : Twice C (t+moves x t S) := by
    constructor
    · intro i
      rw [atAdd,moves_lit]
      exact (shiftLaw S (hx.1 i) (ht.1.1 i)).2
    intro i j e
    rw [atAdd,atAdd,moves_lit,moves_lit]
    linarith [(pairLaw S (hx.2 i j e) (ht.1.2 i j e)).2]
  have le := ht.2 _ h
  rw [dotProduct_add] at le
  refine ⟨⟨fun i ↦ ?_,fun i j e ↦ ?_⟩,by rw [dotProduct_sub]; omega⟩
  · rw [atSub,moves_lit]
    exact (shiftLaw S (hx.1 i) (ht.1.1 i)).1
  rw [atSub,atSub,moves_lit,moves_lit]
  linarith [(pairLaw S (hx.2 i j e) (ht.1.2 i j e)).1]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

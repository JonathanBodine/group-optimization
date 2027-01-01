import GeneralDeltaIP.Paper6.CompactElimination

/-! # Price tests for a fixed multiset of steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {D : Type} {n m k : ℕ}

def count (f : D → Fin n) (S : Finset D) (i : Fin n) : ℤ :=
  ↑(S.filter fun a ↦ f a = i).card

def diff (i j : Fin k) (l : Fin k) : ℤ :=
  (if j = l then 1 else 0) - if i = l then 1 else 0

theorem dot_count (f : D → Fin n) (S : Finset D) (x : Fin n → ℤ) :
    count f S ⬝ᵥ x = ∑ a ∈ S, x (f a) := by
  rw [← sum_fiberwise S f]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  have eq : ∑ a ∈ S.filter (fun a ↦ f a = i), x (f a) =
      ∑ _a ∈ S.filter (fun a ↦ f a = i), x i :=
    sum_congr rfl fun a ha ↦ congrArg x (mem_filter.mp ha).2
  rw [eq,sum_const,nsmul_eq_mul]
  rfl

theorem dot_diff (i j : Fin k) (w : Fin k → ℤ) : diff i j ⬝ᵥ w = w j - w i := by
  simp [dotProduct,diff,sub_mul,ite_mul,sum_sub_distrib]

theorem change_prices [Fintype D] (f : D → Fin n) (w v : Fin k → ℤ)
    (small : Fintype.card D ≤ m) (pos : 0 < m) (tests : Preserves w v (bound n m))
    (i j : Fin k) (b : Finset D → Fin k) (last : b univ = j)
    (x : Fin n → ℤ) (z : ℤ) (hz : 0 < z)
    (cost : ∑ a, x (f a) = z*(w j - w i))
    (ok : ∀ S, z*(w (b S) - w i) ≤ ∑ a ∈ S, x (f a)) :
    ∃ y : Fin n → ℤ, ∑ a, y (f a) = dilation n m * (v j - v i) ∧
      ∀ S, dilation n m * (v (b S) - v i) ≤ ∑ a ∈ S, y (f a) := by
  let U : Option (Finset D) → Fin n → ℤ :=
    fun a ↦ Option.elim a (count f univ) (fun S ↦ -count f S)
  let V : Option (Finset D) → Fin k → ℤ :=
    fun a ↦ Option.elim a (diff i j) (fun S ↦ -diff i (b S))
  have count_bound (S t) : |count f S t| ≤ m := by
    unfold count
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (card_le_univ _).trans small
  have diff_bound (l t) : |diff i l t| ≤ m := by
    unfold diff
    split_ifs <;> norm_num <;> omega
  have hu (a t) : |U a t| ≤ m := by
    cases a with
    | none => exact count_bound _ _
    | some S => exact (abs_neg _).trans_le (count_bound S t)
  have hv (a t) : |V a t| ≤ m := by
    cases a with
    | none => exact diff_bound _ _
    | some S => exact (abs_neg _).trans_le (diff_bound (b S) t)
  have works (a) : U a ⬝ᵥ x ≤ z * (V a ⬝ᵥ w) := by
    cases a with
    | none =>
      change count f univ ⬝ᵥ x ≤ z * (diff i j ⬝ᵥ w)
      rw [dot_count,dot_diff,cost]
    | some S =>
      change (-count f S) ⬝ᵥ x ≤ z * ((-diff i (b S)) ⬝ᵥ w)
      rw [neg_dotProduct,neg_dotProduct,dot_count,dot_diff,mul_neg,neg_le_neg_iff]
      exact ok S
  obtain ⟨y,hy⟩ := preserve U V hu hv w v tests x z hz works
  have sub (S : Finset D) : dilation n m * (v (b S) - v i) ≤ ∑ a ∈ S, y (f a) := by
    have h : (-count f S) ⬝ᵥ y ≤ dilation n m * ((-diff i (b S)) ⬝ᵥ v) := hy (some S)
    rwa [neg_dotProduct,neg_dotProduct,dot_count,dot_diff,mul_neg,neg_le_neg_iff] at h
  have le : count f univ ⬝ᵥ y ≤ dilation n m * (diff i j ⬝ᵥ v) := hy none
  rw [dot_count,dot_diff] at le
  exact ⟨y,le.antisymm (by simpa [last] using sub univ),sub⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

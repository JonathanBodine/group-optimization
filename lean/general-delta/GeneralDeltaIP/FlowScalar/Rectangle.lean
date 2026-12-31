import GeneralDeltaIP.FlowScalar.Rank

/-! # Rectangle data force the occupied cells to be exactly that rectangle -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m b c : ℕ} {H : Height}

theorem rect_rank (p b c k : ℕ) : rank (rect p b c) k =
    (min (p-b) k : ℕ) + ((min (p+c) k - (p-b+c) : ℕ) : ℤ) := by
  have e : rect p b c ∩ range k = range (min (p-b) k) ∪ Ico (p-b+c) (min (p+c) k) := by
    ext i
    simp only [rect,mem_inter,mem_range,mem_union,mem_Ico]
    omega
  have dis : Disjoint (range (min (p-b) k)) (Ico (p-b+c) (min (p+c) k)) :=
    disjoint_left.mpr fun i h g ↦ by simp at h g; omega
  rw [rank,e,card_union_of_disjoint dis,card_range,Nat.card_Ico,Nat.cast_add]

theorem rect_height (hb : b ≤ p) (hc : c ≤ m) (h : Admissible p m (rect p b c) H)
    (r a : ℕ) : H r a = (min (b-r) (c-a) : ℕ) := by
  have west (r) : H r 0 = (min (b-r) c : ℕ) := by
    by_cases g : r ≤ p
    · rw [h.2.2.1 r g,rim,rect_rank]
      omega
    rw [h.1 r 0 (.inl (by omega))]
    omega
  have south (a) : H 0 a = (min b (c-a) : ℕ) := by
    by_cases g : a ≤ m
    · rw [h.2.2.2 a g,rim,rect_rank]
      omega
    rw [h.1 0 a (.inr (by omega))]
    omega
  have down (r a) : H r a ≤ H r 0 := by
    induction a with
    | zero => exact le_rfl
    | succ a ih => exact (sub_nonneg.mp (h.2.1 r a).2.1.1).trans ih
  have left (r a) : H r a ≤ H 0 a := by
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (sub_nonneg.mp (h.2.1 r a).1.1).trans ih
  have nn (r a) : 0 ≤ H r a := by
    have g (k : ℕ) : H (r+k) a ≤ H r a := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (sub_nonneg.mp (h.2.1 (r+k) a).1.1).trans ih
    simpa only [h.1 (r+p) a (.inl (by omega))] using g p
  induction r generalizing a with
  | zero => simpa using south a
  | succ r ih =>
    cases a with
    | zero => simpa using west (r+1)
    | succ a =>
      have l := left (r+1) (a+1)
      have d := down (r+1) (a+1)
      rw [south] at l
      rw [west] at d
      have t := (h.2.1 r a).2.2.2
      rw [ih] at t
      have := nn (r+1) (a+1)
      omega

private theorem trim {n m : ℕ} (h : n ≤ m) (f : ℕ → ℤ) :
    (∑ j ∈ range m, if j < n then f j else 0) = ∑ j ∈ range n, f j := by
  have e : (range m).filter (· < n) = range n := by ext; simp; omega
  rw [← sum_filter,e]

theorem rect_price (V : Finset ℕ → ℤ) (hb : b ≤ p) (hc : c ≤ m)
    (h : Admissible p m (rect p b c) H) :
    price V p m H = V (rect p b c) - V (range p) := by
  have cell (r a) : H r a - H (r+1) (a+1) = if r < b ∧ a < c then 1 else 0 := by
    rw [rect_height hb hc h,rect_height hb hc h]
    split <;> omega
  have row (r) : (∑ a ∈ range m, diff V p r a * (H r a - H (r+1) (a+1))) =
      if r < b then V (rect p (r+1) c) - V (rect p r c) else 0 := by
    by_cases small : r < b
    · simp only [cell,small,true_and,↓reduceIte,mul_ite,mul_one,mul_zero]
      rw [trim hc]
      unfold diff
      rw [sum_sub_distrib,sum_range_sub (fun x ↦ V (rect p (r+1) x)),
        sum_range_sub (fun x ↦ V (rect p r x))]
      have zero (r) : rect p r 0 = range p := by ext i; simp [rect]; omega
      rw [zero,zero]
      ring
    simp [small,cell]
  simp only [price,row]
  rw [trim hb,sum_range_sub (fun j ↦ V (rect p j c))]
  simp [rect]

end GroupOptimization.GeneralDeltaIP.FlowScalar

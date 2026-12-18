import GroupOptimization.Minimization.Packs

/-!
# Reverse-rank triangular systems

Column v changes the greedy vector at coordinates up to rank o(v). Once the zero
diagonals have been excluded, the exchange system determines a unique vector on
the active ranks. Each sweep reveals one more rank, starting at the end.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open SchrijverSFM RationalTape
open scoped Matrix

variable {n : ℕ} {o : Order n} {I : Finset (Fin n)} {t : Fin n}
variable {C : Matrix (Fin n) (Fin n) ℚ} {x : Fin n → ℚ}

/-- The first argument of C selects a column, the second is a coordinate. -/
structure Backwards (o : Order n) (I : Finset (Fin n)) (t : Fin n)
    (C : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) : Prop where
  diag : ∀ v ∈ I, C v v ≠ 0
  outside : ∀ v ∉ I, x v = 0
  eqn : ∀ v ∈ I, x v * C v v + ∑ w ∈ I.filter (fun w ↦ o v < o w), x w * C w v =
    (if v = t then 1 else 0)

namespace Backwards

/-- The solved portion after j sweeps. -/
def portion (o : Order n) (x : Fin n → ℚ) (j : ℕ) (v : Fin n) :=
  if n ≤ (o v).val + j then x v else 0

theorem empty (o : Order n) (x : Fin n → ℚ) : portion o x 0 = 0 := by
  funext v
  simp [portion]

theorem full (o : Order n) (x : Fin n → ℚ) : portion o x n = x := by
  funext v
  exact ite_eq_left (Nat.le_add_left ..)

theorem next (h : Backwards o I t C x) (j : ℕ) (v : Fin n) :
    portion o x (j+1) v =
      if v ∈ I ∧ n ≤ (o v).val + (j+1) then
        ((if v = t then 1 else 0) -
          ∑ w, if w ∈ I ∧ o v < o w then portion o x j w * C w v else 0) / C v v
      else 0 := by
  split
  · rename_i hv
    rw [portion, ite_eq_left hv.2]
    have he : (∑ w, if w ∈ I ∧ o v < o w then portion o x j w * C w v else 0) =
        ∑ w ∈ I.filter (fun w ↦ o v < o w), x w * C w v := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun w ↦ w ∈ I ∧ o v < o w) =
          I.filter (fun w ↦ o v < o w) := by ext; simp
      rw [hf]
      apply Finset.sum_congr rfl
      intro w hw
      have hr := (Finset.mem_filter.mp hw).2
      rw [portion, ite_eq_left (by omega)]
    rw [he, eq_div_iff (h.diag v hv.1)]
    exact eq_sub_iff_add_eq.mpr (h.eqn v hv.1)
  · rename_i hv
    by_cases hi : v ∈ I
    · exact ite_eq_right fun he ↦ hv ⟨hi, he⟩
    · simp [portion, h.outside v hi]

private theorem upper_det_ne {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → ℕ) (hr : Function.Injective r) (A : Matrix α α ℚ)
    (ht : ∀ i j, r j < r i → A i j = 0) (hd : ∀ i, A i i ≠ 0) : A.det ≠ 0 := by
  let _ := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular (M := A) (fun {i j} h ↦ ht i j h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private def lhs (o : Order n) (I : Finset (Fin n)) (C : Matrix (Fin n) (Fin n) ℚ) :
    Matrix I I ℚ :=
  fun i j ↦ if i = j then C i i else if o i < o j then C j i else 0

private theorem nonsingular (h : Backwards o I t C x) : (lhs o I C).det ≠ 0 := by
  refine upper_det_ne (fun i ↦ (o i.val).val) ?_ _ ?_ ?_
  · exact fun _ _ e ↦ Subtype.ext (o.injective (Fin.ext e))
  · intro i j hij
    have hn : i ≠ j := by rintro rfl; exact (lt_irrefl _ hij)
    simp [lhs, hn, not_lt_of_ge (show o j ≤ o i from le_of_lt hij)]
  · intro i; simpa [lhs] using h.diag i i.2

private theorem system (h : Backwards o I t C x) :
    lhs o I C *ᵥ (fun i ↦ x i.val) = fun i ↦ if i.val = t then 1 else 0 := by
  funext i
  change (∑ j : I, lhs o I C i j * x j.val) = _
  calc
    _ = ∑ j : I, ((if i = j then x i * C i i else 0) +
        if o i < o j then x j * C j i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : i = j
      · subst j; simp [lhs, mul_comm]
      · simp [lhs, he, mul_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
      rw [Finset.sum_coe_sort I (fun j ↦ if o i < o j then x j * C j i else 0),
        ← Finset.sum_filter]
      exact h.eqn _ i.2

/-- Bit lengths of the solved coordinates are bounded by signed minors of the system. -/
theorem size {B : ℕ} (h : Backwards o I t C x) (hc : ∀ i j, ratSize (C i j) ≤ B)
    (v : Fin n) : ratSize (x v) ≤ linearSize n (B+3) + 2 := by
  by_cases hv : v ∈ I
  · have hn : Fintype.card I ≤ n := by simpa using I.card_le_univ
    have ha : ∀ i j : I, ratSize (lhs o I C i j) ≤ B + 3 := by
      intro i j
      unfold lhs
      split_ifs <;> first | exact (hc _ _).trans (Nat.le_add_right ..) | simp
    refine (size_solution hn h.nonsingular h.system ha ?_ ⟨v, hv⟩).trans (Nat.le_add_right ..)
    intro i; split <;> simp
  · simp [h.outside v hv]

end Backwards

end GroupOptimization.GroupSFM.Schrijver

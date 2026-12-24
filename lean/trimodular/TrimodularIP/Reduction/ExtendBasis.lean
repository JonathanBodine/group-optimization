import TrimodularIP.Reduction.SplitMatrix

/-!
# Extending a row basis through the unit-box split (Proposition 2.3)

Append every private unit row to the selected original rows, in the
order of their private columns. The determinant is unchanged, including
its sign. The statement also covers singular row selections.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} {n r : ℕ}

/-- First take the final row of each selected block, then every private
unit row, including those belonging to blocks outside the selection. -/
def extendRows (f : Fin n → ι) (r : ℕ) : Fin (n+r) → ι ⊕ Fin r :=
  Fin.append (Sum.inl ∘ f) Sum.inr

theorem extendRows_old (f : Fin n → ι) (i : Fin (n+r)) :
    extendRows f (r+1) i.castSucc = keep (extendRows f r i) := by
  induction i using Fin.addCases with
  | left i =>
    rw [show (i.castAdd r).castSucc = i.castAdd (r+1) from rfl]
    simp [extendRows,keep]
  | right i =>
    rw [show (Fin.natAdd n i).castSucc = Fin.natAdd n i.castSucc from rfl]
    simp [extendRows,keep]

theorem split_ordered_extension (A : Matrix ι (Fin n) ℤ) (p : Fin r → ι) (f : Fin n → ι) :
    orderedDet (splitMatrix A p) (extendRows f r) = orderedDet A f := by
  induction r with
  | zero =>
    unfold orderedDet
    apply congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.det)
    ext i j
    have he : extendRows f 0 i = .inl (f i) :=
      Fin.append_left (Sum.inl ∘ f) Sum.inr i
    simp only [submatrix_apply,id_eq,he,split_zero]
  | succ r ih =>
    have hu : extendRows f (r+1) (Fin.last (n+r)) = .inr (Fin.last r) := by
      rw [show Fin.last (n+r) = Fin.natAdd n (Fin.last r) from rfl]
      simp only [extendRows,Fin.append_right]
    have he : ((splitMatrix A p).submatrix (extendRows f (r+1)) id).submatrix
        (Fin.last (n+r)).succAbove (Fin.last (n+r)).succAbove =
        (splitMatrix A (p ∘ Fin.castSucc)).submatrix (extendRows f r) id := by
      ext i j
      simp [extendRows_old,keep_old]
    rw [← ih (p ∘ Fin.castSucc)]
    unfold orderedDet
    rw [det_succ_row _ (Fin.last (n+r)),sum_eq_single (Fin.last (n+r))]
    · rw [he]
      simp [hu,(split_extension A p).unit,pow_add,← sq]
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm n 2,mul_comm r 2,pow_mul,pow_mul]
      norm_num
    · intro j _ hj
      induction j using Fin.lastCases with
      | last => contradiction
      | cast j => simp [hu,(split_extension A p).zeros]
    · simp

/-- Every row basis extends by the prescribed unit rows. -/
theorem split_basis_extension (A : Matrix ι (Fin n) ℤ) (p : Fin r → ι)
    {f : Fin n → ι} (hf : orderedDet A f ≠ 0) :
    orderedDet (splitMatrix A p) (extendRows f r) ≠ 0 := by
  rw [split_ordered_extension]
  exact hf

end GroupOptimization.TrimodularIP.Short

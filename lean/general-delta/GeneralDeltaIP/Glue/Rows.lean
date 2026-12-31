import GeneralDeltaIP.Glue.Matrix
import GeneralDeltaIP.Glue.Section
import GeneralDeltaIP.Sum.Regular

/-! # The binary row space of the augmented matrix

Signs disappear modulo two. Its row space is the graph of the two marker
differences on the direct sum, so its zero section enforces agreement.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary.Glue

open Matrix Replication

variable {ι κ : Type} {r s : ℕ} {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) κ ℤ}
variable {a : Fin 2 → ι} {b : Fin 2 → κ} {e f : Fin 2 → ℤ}

def checks (a : Fin 2 → ι) (b : Fin 2 → κ) :
    (ι ⊕ κ → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  read (ZMod 2) (Sum.inl ∘ a) - read (ZMod 2) (Sum.inr ∘ b)

private theorem sign_mod_two {z : ℤ} (h : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
  rcases h with rfl | rfl <;> decide

private theorem checked_row (ha : Compatible A a e) (hb : Compatible B b f)
    (i : Fin r ⊕ Fin s) :
    ((checkedMatrix A B a b e f).map (Int.castRingHom (ZMod 2))).row i =
      withChecks (checks a b)
        (((fromBlocks A 0 0 B).map (Int.castRingHom (ZMod 2))).row i) := by
  funext j
  cases j with
  | inl => rfl
  | inr k =>
    cases i with
    | inl i =>
      change ((A i (a k) * e k : ℤ) : ZMod 2) = (A i (a k) : ZMod 2) - ((0 : ℤ) : ZMod 2)
      simp [sign_mod_two (ha.unit k)]
    | inr i =>
      change ((B i (b k) * f k : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) - (B i (b k) : ZMod 2)
      simp [sign_mod_two (hb.unit k),CharTwo.neg_eq]

theorem rowSpace_checkedMatrix (ha : Compatible A a e) (hb : Compatible B b f) :
    rowSpace ((checkedMatrix A B a b e f).submatrix finSumFinEquiv.symm id) =
      (directSum (rowSpace A) (rowSpace B)).map (withChecks (checks a b)) := by
  rw [← rowSpace_blockDiagonal,rowSpace,rowSpace,Submodule.map_span,← Set.range_comp]
  exact congrArg (Submodule.span _) (congrArg Set.range (funext fun i ↦
    checked_row ha hb (finSumFinEquiv.symm i)))

/-- A pair of compatible columns on each side suffices for regularity of
the space of matching words, even before markers are removed. -/
theorem regular_matching [Fintype ι] [Fintype κ]
    (hA : A.IsTotallyUnimodular) (hB : B.IsTotallyUnimodular)
    (ha : Compatible A a e) (hb : Compatible B b f) :
    Regular (matching (rowSpace A) (rowSpace B) a b) := by
  apply regular_inf_ker (checks a b)
  exact ⟨r+s,_,(checkedMatrix_tu hA hB ha hb).submatrix _ _,rowSpace_checkedMatrix ha hb⟩

end GroupOptimization.GeneralDeltaIP.Binary.Glue

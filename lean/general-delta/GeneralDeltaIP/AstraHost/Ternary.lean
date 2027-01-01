import GeneralDeltaIP.AstraHost.Augment

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program


/-! # Recovering signs of residual columns -/

open findingSeparation_aux_search

variable {I J : Type} {A : Matrix I J ℤ} {n k : ℕ}

theorem entry (h : A.IsTotallyUnimodular) (i j) : |A i j| ≤ 1 :=
  (sign_iff_abs_le _).mp (h.apply i j)

theorem two (h : A.IsTotallyUnimodular) (i j x y) :
    |A i x * A j y - A i y * A j x| ≤ 1 := by
  have s := (sign_iff_abs_le _).mp ((Matrix.isTotallyUnimodular_iff A).mp h 2 ![i,j] ![x,y])
  rw [det_fin_two] at s
  exact s

theorem bit_zero {x : ℤ} (h : |x| ≤ 1) : (x : ZMod 2) = 0 ↔ x = 0 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  interval_cases x <;> decide

theorem same {i j : J} (h : A.IsTotallyUnimodular)
    (eq : (A.map (Int.castRingHom (ZMod 2))).col i = (A.map (Int.castRingHom (ZMod 2))).col j) :
    Dir (A.col i) (A.col j) := by
  have e (l : I) : A l i = 0 ↔ A l j = 0 := by
    rw [← bit_zero (entry h l i),← bit_zero (entry h l j),
      show (A l i : ZMod 2) = A l j from congrFun eq l]
  by_cases z : A.col i = 0
  · exact .inl (funext fun l ↦ (congrFun z l).trans ((e l).mp (congrFun z l)).symm)
  obtain ⟨l,hl⟩ := Function.ne_iff.mp z
  have b : A l i ≠ 0 := hl
  have c := (e l).not.mp b
  have bi := abs_le.mp (entry h l i)
  have bj := abs_le.mp (entry h l j)
  have f (t) : A l i * A t j = A l j * A t i := by
    have u := e t
    have v := abs_le.mp (entry h t i)
    have w := abs_le.mp (entry h t j)
    have m := abs_le.mp (two h l t i j)
    rcases show A l i = 1 ∨ A l i = -1 by omega with h₁|h₁ <;>
      rcases show A l j = 1 ∨ A l j = -1 by omega with h₂|h₂ <;>
      simp only [h₁,h₂,one_mul,neg_one_mul] at m ⊢ <;> omega
  rcases show A l i = A l j ∨ A l i = -A l j by omega with a|a
  · left
    ext t
    exact mul_left_cancel₀ c (by simpa [a] using (f t).symm)
  right
  ext t
  apply mul_left_cancel₀ c
  simpa [a] using (f t).symm

theorem tri_mod (hk : k ≤ 2) (t : Bool) :
    binary (tri t k) = binary (template k) := by
  ext i j
  interval_cases k <;> cases t <;> unfold width at j <;> fin_cases i <;> fin_cases j <;> decide

theorem directions {B : Matrix (Fin k) J ℤ} {t : Bool} (hk : k ≤ 2)
    (h : B.IsTotallyUnimodular) (I : Fin (width k) → J)
    (ht : B.submatrix id I = tri t k) (j : J) :
    B.col j = 0 ∨ ∃ i, Dir (B.col j) ((tri t k).col i) := by
  let b := (B.map (Int.castRingHom (ZMod 2))).col j
  by_cases z : b = 0
  · exact .inl (funext fun l ↦ (bit_zero (entry h l j)).mp (congrFun z l))
  obtain ⟨i,hi⟩ := representingSeparation_aux_all_directions hk b z
  rw [← tri_mod hk t] at hi
  refine .inr ⟨i,?_⟩
  rw [← ht] at hi ⊢
  exact same (i := j) (j := I i) h hi.symm

end GroupOptimization.GeneralDeltaIP.Astra.Host

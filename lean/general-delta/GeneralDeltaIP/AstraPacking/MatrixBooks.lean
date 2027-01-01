import GeneralDeltaIP.AstraPacking.MatrixAtoms
import GeneralDeltaIP.AstraPacking.MatrixMass
import GeneralDeltaIP.AstraPacking.MatrixTest

/-! # Theorem 17.3. The rank-five matrix case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Finset Matrix Packing Assembly Gain
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a r m q : ℕ}
    {P : Book I a G} {A : Matrix (Fin r) (Fin a) ℤ}


open MatrixCase

theorem matrixBooks : MatrixBooks := by
  intro q
  refine ⟨q,fun L ↦ ⟨q * (q * 6) * L,?_⟩⟩
  intro G _ _ card S H groups I _ a r P A shape rule R _ z τ w ker ok mark nn load
  choose x b null allow nz sub small using fun h ↦
    MatrixCase.select H shape (ker h) (ok h) (mark h)
  have bound (i : I) : (∑ h, if i ∈ low P (x h) then w h else 0) ≤ (L : ℝ) := by
    refine (sum_le_sum fun h _ ↦ ?_).trans (load i)
    by_cases hi : i ∈ low P (x h)
    · have lo := (mem_filter.mp (sub h hi)).2
      simp [hi,lo]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn h]
  refine MatrixCase.mass card groups (fun h ↦ ∑ i, b h i) (fun h ↦ low P (x h))
    w nz small nn bound ?_
  intro m hm f disj
  exact MatrixCase.test shape rule hm (fun j ↦ x (f j)) (fun j ↦ b (f j))
    (fun j ↦ null (f j)) (fun j ↦ allow (f j)) disj

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word

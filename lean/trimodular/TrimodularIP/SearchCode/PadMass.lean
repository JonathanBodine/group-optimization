import TrimodularIP.SearchCode.Chart

/-! # Padding the mass and loss hypotheses by zero rows -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupConstrainedIP IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {v : Point n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {κ : Type} {F : Matrix κ (Fin n) ℝ}
    {H : Vec ℤ n} {L : Point n →ₗ[ℝ] ℝ} {y : Point n}

theorem pad_mass (h : MassRows D F H) : MassRows (Pad.matrix D) F H := by
  refine ⟨h.loose,Pad.identity h.identityRows,?_,h.residue,h.nonzero⟩
  intro k I J
  by_cases ht : ∀ i, ∃ j, stacked (Pad.matrix D) F (I i) = stacked D F j
  · choose I' hI using ht
    have e : (stacked (Pad.matrix D) F).submatrix I J = (stacked D F).submatrix I' J := by
      ext i j
      exact congrFun (hI i) (J j)
    rw [e]
    exact h.minors k I' J
  push Not at ht
  obtain ⟨l,hl⟩ := ht
  have hz : stacked (Pad.matrix D) F (I l) = 0 := by
    generalize I l = i at hl ⊢
    rcases i with i|i
    · by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
      · exact (hl (.inl ⟨i,hi⟩) (congrArg realVec (Pad.tight ⟨i,hi⟩ D))).elim
      change realVec (Pad.matrix D i) = 0
      rw [Pad.zero hi D]; simp
    exact (hl (.inr i) rfl).elim
  rw [det_eq_zero_of_row_eq_zero (A := (stacked (Pad.matrix D) F).submatrix I J) l
    (fun j ↦ congrFun hz (J j)),abs_zero]
  exact zero_le_one

theorem pad_price (h : ConePrice D L) : ConePrice (Pad.matrix D) L := by
  intro x hx
  apply h
  intro i
  rw [← Pad.same i]
  exact hx _

theorem pad_box : InQ3 (Pad.matrix D) F y ↔ InQ3 D F y := by
  unfold InQ3
  refine and_congr_left fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [← Pad.same i]; exact h _
  by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
  · exact (Pad.same ⟨i,hi⟩ D y).symm ▸ h ⟨i,hi⟩
  have e : (realMat (Pad.matrix D) *ᵥ y) i = 0 := by
    change realVec (Pad.matrix D i) ⬝ᵥ y = 0
    rw [Pad.zero hi]; simp
  rw [e]
  exact ⟨le_rfl,zero_le_one⟩

end GroupOptimization.TrimodularIP.UnitBox.Chart

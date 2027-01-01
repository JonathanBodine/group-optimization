import GeneralDeltaChallenges.AstraPackingMarked
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-! # Exact feasible fractional packing by Farkas duality -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

theorem fromPrices {P : (Fin N → ℤ) → Prop} {b : ℝ}
    (h : ∀ c : Fin N → ℝ, (∀ i, 0 ≤ c i) →
      ∃ y, P y ∧ b * (∑ j, if y j = 0 then 0 else c j) ≤ ∑ j, c j) :
    Packs P b := by
  let ι := {S : Finset (Fin N) // ∃ y, P y ∧ ∀ j, j ∈ S ↔ y j ≠ 0}
  choose y hy mem using fun i : ι ↦ i.property
  let A : Matrix (Unit ⊕ Fin N ⊕ ι) ι ℝ :=
    Matrix.of (Sum.elim (fun _ _ ↦ -1) (Sum.elim
      (fun j i ↦ if y i j = 0 then 0 else 1) (fun i k ↦ if i = k then -1 else 0)))
  let d : Unit ⊕ Fin N ⊕ ι → ℝ :=
    Sum.elim (fun _ ↦ -b) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  suffices ∃ w, A *ᵥ w ≤ d by
    obtain ⟨w,q⟩ := this
    refine ⟨ι,inferInstance,y,w,hy,fun i ↦ ?_,fun j ↦ ?_,?_⟩
    · simpa [A,d,mulVec,dotProduct,ite_mul] using q (.inr (.inr i))
    · simpa [A,d,mulVec,dotProduct,ite_mul] using q (.inr (.inl j))
    simpa [A,d,mulVec,dotProduct] using q (.inl ())
  by_contra hn
  obtain ⟨u,hu,eq,strict⟩ := (Matrix.not_exists_mulVec_le_iff A d).mp hn
  let c := fun j ↦ u (.inr (.inl j))
  let t := u (.inl ())
  have cut : ∑ j, c j < b*t := by
    simp [d,dotProduct,Fintype.sum_sum_type] at strict
    unfold c t
    linarith
  have nn (j) : 0 ≤ c j := hu _
  have pos : 0 < b := pos_of_mul_pos_left (lt_of_le_of_lt (sum_nonneg fun j _ ↦ nn j) cut) (hu _)
  obtain ⟨z,k,v⟩ := h c nn
  let S := univ.filter fun j ↦ z j ≠ 0
  let i : ι := ⟨S,z,k,fun j ↦ by simp [S]⟩
  have price : t ≤ ∑ j, if z j = 0 then 0 else c j := by
    have same (j) : y i j ≠ 0 ↔ z j ≠ 0 := by simpa [i,S] using (mem i j).symm
    have zero (j) : y i j = 0 ↔ z j = 0 := not_iff_not.mp (same j)
    have e := congrFun eq i
    simp [vecMul,dotProduct,A,Fintype.sum_sum_type,mul_ite,zero] at e
    have nn' : 0 ≤ u (.inr (.inr i)) := hu _
    unfold t c
    linarith
  exact cut.not_ge ((mul_le_mul_of_nonneg_left price pos.le).trans v)

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking
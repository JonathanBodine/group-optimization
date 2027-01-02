import TrimodularIP.FallbackCode.Interface

/-! # Computing a functional on positions by locating unit rows -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n}

def IdentityAt (A : Mat ℤ m n) (j : Fin n) (i : Fin m) :=
  ∀ k, A i k = if j = k then 1 else 0

theorem exists_row (h : HasIdentityRows A) (j : Fin n) : ∃ i, IdentityAt A j i := by
  obtain ⟨i,hi⟩ := h.integral j
  refine ⟨i,fun k ↦ ?_⟩
  simpa [mulVec,dotProduct,Pi.single_apply,eq_comm] using hi (Pi.single k 1)

def row (h : HasIdentityRows A) (j : Fin n) := Machine.pick (exists_row h j)

theorem row_at (h : HasIdentityRows A) (j : Fin n) (y : Vec ℤ n) :
    (A *ᵥ y) (row h j) = y j := by
  have he : IdentityAt A j (row h j) := Machine.pick_spec _
  unfold IdentityAt at he
  simp [mulVec,dotProduct,he]

def functional (h : HasIdentityRows A) (H : Vec ℤ n) : Vec ℤ m :=
  fun i ↦ ∑ j, if row h j = i then H j else 0

theorem functional_eval (h : HasIdentityRows A) (H y : Vec ℤ n) :
    functional h H ⬝ᵥ (A *ᵥ y) = H ⬝ᵥ y := by
  simp only [functional,dotProduct,sum_mul]
  rw [sum_comm]
  simp [ite_mul,row_at]

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ i, Mat ℤ (m i) (n i)}
    {H : ∀ i, Vec ℤ (n i)} {j : ∀ i, Fin (n i)}

theorem rowCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (h : ∀ i, HasIdentityRows (A i)) :
    SP E (fun i ↦ .idx (row (h i) (j i)).val) := by
  refine ha.len.selectIndex (fun i ↦ exists_row (h i) (j i)) fun D t hi ↦ ?_
  refine ((hn.pull t).all (R := fun i k ↦ A i.1 i.2 k = if j i.1 = k then 1 else 0)
    ?_).iff fun _ ↦ Iff.rfl
  intro F l hk
  have v := ((((ha.pull t).line hi).pull l).entry hk)
  have b := ((hj.pull (l.trans t)).eq hk).iteQ (Run.oneQ F) (Run.zeroQ F)
  exact (v.eqQ b).iff fun i ↦ by simp [Fin.ext_iff]; split <;> norm_cast

theorem functionalCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hh : SP E (fun i ↦ .integerVector (H i))) (h : ∀ i, HasIdentityRows (A i)) :
    SP E (fun i ↦ .integerVector (functional (h i) (H i))) := by
  refine ha.len.vector fun D t hi ↦ ?_
  change SP D (fun i ↦ .rat (↑(∑ j, if row (h i.1) j = i.2 then H i.1 j else 0) : ℚ))
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero]
  refine (hh.pull t).len.sumQ fun F l hj ↦ ?_
  have hr := rowCode (j := fun i ↦ i.2) (ha.pull (l.trans t)) (hh.pull (l.trans t)).len hj
    (fun i ↦ h i.1.1)
  exact ((hr.eq (hi.pull l)).iteQ ((hh.pull (l.trans t)).entry hj) (Run.zeroQ F)).congr
    fun i ↦ by simp [Fin.ext_iff]
end

end GroupOptimization.TrimodularIP.FallbackCode

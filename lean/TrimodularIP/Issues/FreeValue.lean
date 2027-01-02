import TrimodularIP.Linkage.Dominant
import TrimodularIP.Sites.AnchorGrid
import TrimodularIP.Structure.Minors

/-! # A nonvanishing free row in the proof of Claim 6.A

The opening sentence of the proof says that k = P + H/3 vanishes on E.
Here H1 and H2 hold and k reads one on a vector of E. The fiber minimum
itself is proved independently by `Linkage.freeValue`.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.FreeValue

open Circuits Sites.Projection Matrix Finset Function
open scoped Classical

/-- The manuscript numbers coordinates from one. Site 1 is index zero. -/
def I : Finset (Fin 2) := {0}

def D : Matrix (Fin 2) (Fin 2) ℤ := 1

def F : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ ↦ ![1/3,-1]

def γ : Fin 2 → ℤ := ![1,0]

theorem real_D : realMat D = 1 := by
  ext i j
  simp [D,realMat,Matrix.one_apply]

theorem fullMinors : FullMinorBound (stacked D F) 1 := by
  intro f
  have cases₃ (i : Fin 2 ⊕ Unit) :
      i = .inl 0 ∨ i = .inl 1 ∨ i = .inr () := by
    rcases i with i|u
    · fin_cases i <;> simp
    · simp
  rw [Matrix.det_fin_two]
  simp only [submatrix_apply,id_eq,stacked,real_D]
  rcases cases₃ (f 0) with h|h|h <;> rcases cases₃ (f 1) with g|g|g <;>
    norm_num [h,g,Matrix.one_apply,F,abs_le]

theorem massRows : MassRows D F γ := by
  refine ⟨inferInstance,fun j ↦ ⟨j,fun y ↦ by rw [real_D,one_mulVec]⟩,
    fullMinors.complete zero_le_one ?_,?_,⟨0,by norm_num [γ]⟩⟩
  · exact fun j ↦ ⟨.inl j,fun k ↦ by simp [stacked,real_D,Matrix.one_apply]⟩
  intro i j
  fin_cases j
  · exact ⟨0,by norm_num [F,γ]⟩
  exact ⟨-1,by norm_num [F,γ]⟩

theorem ray : PositionRay D γ := by
  unfold PositionRay
  rw [D,one_mulVec]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro h
    simpa [γ] using congrFun h 0
  · refine ⟨realVec γ,?_⟩
    change realMat (1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ realVec γ = realVec γ
    rw [← D,real_D,one_mulVec]
  · intro y _ hy hs
    apply Set.Subset.antisymm hs
    intro i hi
    fin_cases i
    · intro he
      apply hy
      funext j
      fin_cases j
      · exact he
      by_contra hj
      have := hs (show (1 : Fin 2) ∈ support y from hj)
      simp [γ] at this
    simp [γ] at hi
  · decide
  intro i
  fin_cases i <;> simp [γ]

theorem h1 : LocalData D F γ I := by
  refine ⟨massRows,?_,?_⟩
  · intro i hi
    have ei : i = 0 := by simpa [I] using hi
    exact ⟨γ,ray,by simp [D,ei,γ],fun j hj ne ↦ (ne (by simpa [I,ei] using hj)).elim⟩
  intro r
  simp [I,D,γ,dotProduct,Fin.sum_univ_two]

theorem h2 : Excludes D F γ := by
  intro r h hr
  have hb := h.1 0
  rw [real_D,one_mulVec] at hb
  simp only [realVec_apply] at hb
  have hb' : 0 ≤ r 0 ∧ r 0 ≤ 1 := by exact_mod_cast hb
  simp [TargetResidue,γ,dotProduct,Fin.sum_univ_two] at hr
  omega

theorem free : Free D I (centered F ()) := by
  intro y hy
  obtain ⟨hn,hz⟩ := hy
  specialize hz 0 (by simp [I])
  rw [real_D,one_mulVec] at hn hz
  have e : y 0 = 0 := by simpa [bit] using hz
  change 0 ≤ -(F () ⬝ᵥ y)
  simpa [dotProduct,Fin.sum_univ_two,F,e] using (show 0 ≤ y 1 from hn 1)

/-- All standing hypotheses hold but k(e₂) = 1 on the zero-site fiber E. -/
theorem counterexample :
    LocalData D F γ I ∧ Excludes D F γ ∧ Free D I (centered F ()) ∧
    ![0,1] ∈ fiber D I ∅ ∧
    centered F () ![0,1] + wt D I ![0,1] / 3 = 1 := by
  refine ⟨h1,h2,free,?_,?_⟩
  · simp only [fiber,Set.mem_ofPred_eq,real_D,one_mulVec]
    exact ⟨fun i ↦ by fin_cases i <;> simp,by simp [I,bit]⟩
  rw [wt_eval,real_D,one_mulVec]
  change -(F () ⬝ᵥ ![0,1]) + _ = _
  norm_num [dotProduct,Fin.sum_univ_two,F,I]

/-- The vanishing assertion in the first sentence of the proof fails. -/
theorem not_vanishing :
    ¬ ∀ y ∈ fiber D I ∅, centered F () y + wt D I y / 3 = 0 := by
  intro h
  obtain ⟨_,_,_,hy,he⟩ := counterexample
  exact one_ne_zero (he.symm.trans (h _ hy))

end GroupOptimization.TrimodularIP.Issues.FreeValue

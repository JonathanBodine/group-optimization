import GeneralDeltaIP.Paper6.ArityDense
import GeneralDeltaIP.Paper6.ArityDenseCode

/-! # Passing a full-row-rank block matrix to simultaneous replacement -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Matrix Function Polyhedra Binary PortMinor
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Dense

variable {I Y : Type} [DecidableEq I] {t : ℕ} {h n : I → ℕ}
    {A : ∀ i, Dense (h i) t (n i)} {F : Y → Flag t × Flag t}

theorem privateFull (full : LinearIndependent ℚ (matrix A F).row) (i : I) :
    LinearIndependent ℚ (rat (A i).M).row := by
  let ix (j : Fin (h i)) : Fin t ⊕ PortMinor.Rows h := .inr ⟨i,j⟩
  have inj : Injective ix := by
    intro a b
    simp [ix]
  have part := full.comp ix inj
  rw [Fintype.linearIndependent_iff] at part ⊢
  intro c eq
  apply part c
  funext e
  rcases e with ⟨k,a⟩|y
  · by_cases same : i = k
    · subst k
      simpa [Finset.sum_apply,ix,matrix,privateRows,Panel.privatePart,panel,raw]
        using congrFun eq a
    simp [Finset.sum_apply,ix,matrix,privateRows,same]
  simp [Finset.sum_apply,ix,matrix]

end Dense

theorem denseInput : DenseInput := by
  refine ⟨denseCode,?_⟩
  intro I Y inst t h n A F ok legal full
  refine ⟨Dense.original A F,fun i ↦ Dense.ready _ (ok i) (Dense.privateFull full i),
    fun i ↦ Dense.distinct _,legal,?_⟩
  rwa [Dense.original]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

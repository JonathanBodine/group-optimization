import GeneralDeltaChallenges.Paper6Raw
import GeneralDeltaIP.Paper6.WingOutput
import GeneralDeltaIP.Cap.Duality

/-! # Clearing the original export rows without changing any site assignment -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h m n v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

open Binary PortMinor Schur PortSign Charts

namespace Raw

variable {h m n : ℕ} {R : Raw h m n} {I : Fin h → Fin n}

def clear (R : Raw h m n) (I : Fin h → Fin n) : Input h m n :=
  ⟨normT R.M I,Matrix.of (fun i ↦ wipe R.M I (R.P i)),I⟩

theorem sameKernel (hi : IsUnit (R.M.submatrix id I).det) :
    dependencies (overQ (R.clear I).privateRows) = dependencies (overQ R.M) := by
  have h := congrArg Binary.dual (private_space hi)
  rw [Cap.dual_rowSpace,Cap.dual_rowSpace] at h
  exact h

theorem sameImage (hi : IsUnit (R.M.submatrix id I).det)
    (x : Fin n → ℚ) (hx : x ∈ dependencies (overQ R.M)) :
    overQ (R.clear I).exportRows *ᵥ x = overQ R.P *ᵥ x := by
  have h : x ∈ dual (Cap.rowSpace R.M) := by rw [Cap.dual_rowSpace]; exact hx
  ext i
  have eq := mem_dual.mp h _ (row_adjust hi (R.P i))
  rw [sub_dotProduct,sub_eq_zero] at eq
  exact eq.symm

theorem ready (good : R.Ready) (hi : IsUnit (R.M.submatrix id I).det) :
    (R.clear I).Ready := by
  refine ⟨factor_tu good.tu I hi.ne_zero (mul_norm hi),columns hi,?_,?_⟩
  · exact Matrix.ext fun i j ↦ wiped hi (R.P i) j
  intro x hx hx'
  rw [sameKernel hi] at hx
  rw [sameImage hi x hx.1]
  exact good.coherent x hx hx'

theorem sameRows (hi : IsUnit (R.M.submatrix id I).det)
    (q : Site m → ℚ) (w : Fin n → ℚ) :
    (R.clear I).permits q w ↔ R.permits q w := by
  let S := Cap.rowSpace R.M
  have h : pin q ᵥ* rat R.P - pin q ᵥ* rat (R.clear I).exportRows ∈ S := by
    rw [vecMul_eq_sum,vecMul_eq_sum,← Finset.sum_sub_distrib]
    apply S.sum_mem
    intro i _
    rw [← smul_sub]
    exact S.smul_mem _ (row_adjust hi (R.P i))
  have eq : Cap.rowSpace (R.clear I).privateRows = S := private_space hi
  rw [Input.permits,permits,eq]
  constructor
  · intro u
    convert! S.sub_mem u h using 1
    abel
  intro u
  convert! S.add_mem u h using 1
  abel

end Raw

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

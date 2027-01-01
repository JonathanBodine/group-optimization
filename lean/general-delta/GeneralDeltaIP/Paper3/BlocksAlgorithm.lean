import GeneralDeltaIP.Paper3.BlocksApply
import GeneralDeltaIP.Paper3.BlocksCharges
import GeneralDeltaIP.Paper3.BlocksProcess

/-!
# The deterministic simultaneous decomposition (Lemma 3.18)
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Test Test.Code
open Module (finrank)
open scoped Classical


theorem polynomialBlocks : PolynomialBlocks := by
  intro K I E W J _ _ _ _ _ M p P s L id inside lay run
  refine ⟨solve_charge M p P s L,?_⟩
  let init j := (process M p P (s j) (L j)).out
  let D j := (init j).discard
  let t j := (init j).tag
  have tests (j : J) : EndTest M p P (s j) (L j) (D j) (t j) :=
    process_ok id inside (lay j) (L j)
  exact ready id inside lay tests (combine_ok M p P s D t)

end GroupOptimization.GeneralDeltaIP.Paper.S3

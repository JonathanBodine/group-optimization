import GeneralDeltaIP.ReadingProgram.Space
import GeneralDeltaIP.ReadingProgram.Inverse
import GeneralDeltaIP.ReadingWire.Results
import GeneralDeltaIP.ReadingRoots.Results

/-! # Bounding total negative packing in a grounded display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem prepared : Prepare := by
  intro N m D A simple root cap
  obtain ⟨left,small⟩ := inverse A simple root
  have eq := readSpace (prepare A) left
  refine ⟨eq, simple_signs A simple,left,small,?_⟩
  intro p B dis bad
  exact Nat.le_log_of_pow_le (by decide)
    ((packBound (prepare A) left B dis bad).trans (eq ▸ cap))

theorem pure : Pure := by
  rintro D N X z ⟨bound,m,A,rfl,rfl,simple,root⟩
  obtain ⟨eq,ready⟩ := prepared A simple root bound
  exact representation _ _ _ _ ⟨prepare A,rfl,eq,ready⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading

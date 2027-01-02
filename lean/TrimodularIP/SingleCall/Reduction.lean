import TrimodularIP.SingleCall.Contract
import TrimodularIP.SingleCall.Invoke
import TrimodularIP.SingleCall.Lineality
import TrimodularIP.SingleCall.Window

/-! # Proposition 2.3 at arbitrary rank -/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

theorem reduction : Once initial limit answer := by
  have input : Act initial source := Act.arg _ rfl
  exact arbitrary (I := fun i : Input ↦ i.val)
    (fun {_ _ _} ↦ full) input (fun i ↦ i.2)

/-- The complete one-call statement, including the two separate programs
and their bounds. Neither program is given the unit-box algorithm. -/
theorem timed : Timed := timed_of_once reduction

/-- Apply the very same reduction, with the query answered by an actual
binary-time algorithm. Its single reply is stored before decoding. -/
theorem compose (solve : UnitBox.BinarySolver) : Trimodular := by
  have input : Act initial source := Act.arg _ rfl
  obtain ⟨z,hz,ok⟩ := reduction.run limit_time input solve
  obtain ⟨q,d,e,run⟩ := Act.finish (N := size) (src := source) (h := source_words)
    (accept := answer) hz ok
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end GroupOptimization.TrimodularIP.SingleCall

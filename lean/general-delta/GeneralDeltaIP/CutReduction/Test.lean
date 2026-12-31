import GeneralDeltaIP.CutReduction.Tags
import GeneralDeltaIP.MatrixTables.Requests

/-! # The short-family test for a corner system

A disjoint family of cuts has at most one low trace per corner. The
remaining high traces give a bounded correction to that corner. The
combined transfers are the cyclic differences of the common integer
potential counting how many cuts contain each vertex.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable [Fintype V] [Fintype I] {T : I → TransferTable G} {c : I → Fin 3 → V}
  {q : ℕ}

theorem test (rule : Rule T c q) : (system T c).Test q := by
  intro m size X a _ ok apart zero
  let x := fun v ↦ ∑ j, if v ∈ X j then (1 : ℤ) else 0
  let b := fun i ↦ ∑ j, decode (a j) i
  have request (i) : (T i).Request q (delta (x ∘ c i)) (b i) := by
    unfold x b
    rw [trace_sum]
    apply MatrixTables.request size (fun j ↦ allowed (ok j) i)
    intro j k ne lowJ
    by_contra lowK
    exact apart ne (.inl i) (changes_of_low lowJ) (changes_of_low lowK)
  have eq : ∑ i, b i = ∑ j, ∑ l, a j l := by
    unfold b
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ total (a j)
  have label := congrArg Prod.fst eq
  have value := congrArg Prod.snd eq
  simp only [Prod.fst_sum] at label
  simp only [Prod.snd_sum] at value
  exact value.symm.trans (rule x b request (label.trans zero))

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction

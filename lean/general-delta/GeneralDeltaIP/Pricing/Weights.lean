import GeneralDeltaIP.Pricing.WeightsCode

/-! # Calling the binary solver with unbounded integral prices

This is the last step of the reduction to a short question. One may build
the replicated instance with its exact prices, compress that objective,
then pass through the solver's answer unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

variable {D g a : ℕ}

/-- In a larger program, only the dimensions and the width of the
nonobjective data must already be bounded in the outer time parameter. -/
theorem BinarySolverAt.solveWeighted {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data}
    (solve : BinarySolverAt D g a) (arg : Act E (fun i ↦ (J i).input))
    (valid : ∀ i, Eligible D g a (J i))
    (budget : Time E.N (fun i ↦ (J i).size + (nonobjective (J i)).width)) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z := by
  obtain ⟨q, d, e, run⟩ := solve
  obtain ⟨out, hout, ok⟩ := subroutine (compressAct (J := J) arg) (compressTime budget)
    fun i ↦ run (compress (J i)) (valid i).compress
  refine ⟨out, hout, fun i ↦ ?_⟩
  obtain ⟨z, enc, hz⟩ := ok i
  exact ⟨z, enc, (correct_compress (valid i) z).mp hz⟩

/-- The compiled solver has a uniform time bound in the smaller parameter,
and the full original input width is accounted for in its storage bound. -/
theorem BinarySolverAt.arbitraryWeights (solve : BinarySolverAt D g a) :
    ArbitraryWeightsAt D g a := by
  let X := {J : Center.Data // Eligible D g a J}
  let J := fun i : X ↦ i.val
  let N := fun i ↦ (J i).size + (nonobjective (J i)).width
  let src := fun i ↦ (J i).input
  have words : Time N (fun i ↦ (src i).words) := by
    obtain ⟨k, hk⟩ := Time.bound centerInputWords
    have h : Time N (fun i ↦ (J i).size) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    exact ((h.add (.const 2)).pow k).mono fun i ↦ hk (J i)
  let F := make N src words
  have arg : Act F src := Act.arg _ rfl
  obtain ⟨_, hout, ok⟩ := solve.solveWeighted (J := J) arg (fun i ↦ i.property) Small.base
  obtain ⟨q, d, e, run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z) hout ok
  exact ⟨q, d, e, fun K h ↦ run ⟨K, h⟩⟩

end GroupOptimization.GeneralDeltaIP.Pricing

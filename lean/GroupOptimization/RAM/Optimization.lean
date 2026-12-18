import GroupOptimization.RAM.Positive

/-!
# From the scalar/address RAM theorem to register programs

The selected source machine, program and resource bounds precede all
input dimensions. The standalone program executes with no oracle. In an
arbitrary caller, all input computations and their queries are charged
as well. Only positive-dimensional LPs are in the domain of this bridge.
-/

namespace GroupOptimization.GroupSFM.Machine

open OAI.Optimization.LinearProgramming

universe w

theorem OptimizationRAM.program (M : OptimizationRAM) : LPProgram.{w} M.solve := by
  intro Ω E m d A b c pm pd hm hd ha hb hc
  let π := fun u : Ω ↦ (⟨m u, d u, pm u, pd u, A u, b u, c u⟩ : PositiveLP)
  exact M.standalone.call π (hm.idx_time.add hd.idx_time) ((hm.both hd).both
    (ha.both (hb.both hc)))

/-- A single certified output rule usable in every calling environment. -/
theorem lpProgram (h : StronglyPolynomialOptimization) :
    ∃ solve : LPSolver, LPCorrect solve ∧ LPProgram.{w} solve := by
  obtain ⟨M⟩ := OptimizationRAM.exists_of h
  exact ⟨M.solve, M.correct, M.program⟩

end GroupOptimization.GroupSFM.Machine

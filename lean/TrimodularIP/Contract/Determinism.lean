import TrimodularIP.Main
import TrimodularIP.Contract.Encoding
import GroupOptimization.RAM.Determinism

/-!
# Reading the quantifiers in the challenge

Paper II's integer machine is deterministic. Consequently the existence
of a successful run in the challenge gives uniqueness of the complete
execution result and validates every possible decoding of that result.
-/

namespace GroupOptimization.TrimodularIP

open GroupSFM.Machine IP

/-- Every rational objective can be supplied. The general input format
also permits fractions given by noncanonical numerators and denominators. -/
theorem rationalObjectives (n : ℕ) : Function.Surjective (@Fractions.val n) := by
  intro c
  exact ⟨⟨fun j ↦ (c j).num, fun j ↦ (c j).den, fun j ↦ (c j).den_pos⟩,
    funext fun j ↦ Rat.num_div_den (c j)⟩

/-- Theorem 1.1 with uniqueness of cost, output and decoded answer.
The optimal integer point itself need not be unique. -/
theorem trimodularDeterministic :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, RankMinors I.A 3 →
      (∃! run : Cost × Value, IExec q I.input run.1 run.2) ∧
      ∀ t out, IExec q I.input t out →
        t.calls = 0 ∧ t.time ≤ (I.m + I.n + 2)^d ∧
        t.bits ≤ (I.m + I.n + I.input.width + 2)^e ∧
        ∃! a : Answer I.n, out = .ipAnswer a ∧ I.Correct a := by
  obtain ⟨q,d,e,solve⟩ := trimodular
  refine ⟨q,d,e,fun I hI ↦ ?_⟩
  obtain ⟨t,out,run,hc,ht,hb,a,enc,ok⟩ := solve I hI
  constructor
  · refine ⟨(t,out),run,fun r hr ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hr.deterministic run
    exact Prod.ext h₁ h₂
  intro u v hv
  obtain ⟨rfl,rfl⟩ := run.deterministic hv
  simp only [one_mul] at ht hb
  exact ⟨hc,ht,hb,a,⟨enc,ok⟩,fun b h ↦ answer_injective (h.1.symm.trans enc)⟩

end GroupOptimization.TrimodularIP

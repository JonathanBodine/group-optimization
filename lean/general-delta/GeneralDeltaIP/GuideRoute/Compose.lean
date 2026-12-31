import GeneralDeltaChallenges.KernelGuide
import GeneralDeltaIP.Program.Basic

/-! # Composing the guide finder and the guided solver

Both calls use the original dimension sum as the time parameter.
The width of the computed matrix is covered by the first call's
register bound when the second call reads it alongside the input.
-/

namespace GroupOptimization.GeneralDeltaIP

open TrimodularIP.Program

theorem GuideFinder.solve {Δ k a : ℕ} (f : GuideFinder Δ k a) (s : WithGuide Δ k a) :
    SolvableAt Δ := by
  obtain ⟨_,_,_,find⟩ := f
  obtain ⟨_,_,_,solve⟩ := s
  apply (solvableAt_iff Δ).mpr
  apply Program.finish
  intro Ω E I arg promised
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  obtain ⟨_,matrix,ok⟩ := subroutine arg dim fun i ↦ find (I i) (promised i)
  choose h T encoded valid using ok
  have request := arg.pair (actCongr matrix encoded)
  exact subroutine request dim fun i ↦ solve (I i) (T i) (promised i) (valid i)

end GroupOptimization.GeneralDeltaIP

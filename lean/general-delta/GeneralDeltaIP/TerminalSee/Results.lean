import GeneralDeltaChallenges.TerminalFour
import GeneralDeltaIP.TerminalWitness.Results
import GeneralDeltaIP.SignalSplit.Basic

/-! # A line exposing each pair of active coordinates

The witness sees both requested bits. Its trace is a generated line,
so the weight bound leaves no room for a third bit.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function

theorem seePairs : SeePairs := by
  intro K _ _ _ M _ X B u rank strong out _ _ tr a ha b hb ne
  obtain ⟨_,⟨x,hx,rfl⟩,ax⟩ := ha
  obtain ⟨_,⟨y,hy,rfl⟩,by'⟩ := hb
  obtain ⟨z,hz,line,az,bz⟩ := witness X B rank strong out
    ((LinearMap.proj a).comp u) ((LinearMap.proj b).comp u)
    ⟨x,hx,ax⟩ ⟨y,hy,by'⟩
  refine ⟨z,hz,line,?_⟩
  obtain ⟨D,sub,eq⟩ := line
  have gen := tr D sub
  rw [eq] at gen
  have small : wt (u z) ≤ 2 := by
    refine SignalSplit.line_light gen ⟨z,Submodule.mem_span_singleton_self _,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl|rfl
    · exact .inl (by rw [zero_smul,map_zero])
    exact .inr (by rw [one_smul])
  have inside : ({a,b} : Set M) ⊆ support (u z) := by
    rintro i (rfl|rfl)
    · exact az
    exact bz
  apply bits_equal
  rw [support_pair ne]
  exact (Set.eq_of_subset_of_ncard_le inside (by rw [Set.ncard_pair ne]; exact small)).symm

end GroupOptimization.GeneralDeltaIP.Terminal

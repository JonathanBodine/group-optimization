import TrimodularChallenges.Representative
import TrimodularIP.Representatives.Representative
import TrimodularIP.RepresentativeCode.Timed

/-! # Both clauses of Theorem 1.2 in the public statement -/

namespace GroupOptimization.TrimodularIP

open Circuits GroupSFM.Machine

/-- The same integer program meets the binary bounds because the input
has at least m words for the matrix and n for the row h. -/
theorem representingCongruence : RepresentingCongruence := by
  constructor
  · intro ι κ _ _ T p h x c ht hp hb hx hn hc hcover
    obtain ⟨a,ha,hcost⟩ :=
      Representatives.representingCongruence ht hp hb hx hn hc hcover
    exact ⟨a,fun y hy ↦ ha y (mem_null.mpr hy),hcost⟩
  obtain ⟨program,d,e,run⟩ := RepresentativeCode.timedKernelRepresentative
  refine ⟨program,d,e,?_⟩
  intro m n T p h x c X C input ht hp hb hx hn hc hcover
  obtain ⟨t,out,he,hcalls,htime,hbits,a,ho,ha,hcost⟩ :=
    run T p h x c ht hp hb hx hn hc hcover
  have hs : m + n ≤ input.words + input.width := by
    apply le_add_right
    simp only [input,Value.words,Value.integerMatrix,Value.integerVector,Value.rats]
    omega
  refine ⟨t,out,he,hcalls,?_,?_,a,ho,fun y hy ↦ ha y (mem_null.mpr hy),hcost⟩
  · exact htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right hs _) _))
  exact hbits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _))

end GroupOptimization.TrimodularIP

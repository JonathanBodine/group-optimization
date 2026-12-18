import OAI.Optimization.LinearProgramming.Lattice.BitSelectorConstants
import OAI.Optimization.LinearProgramming.Lattice.DyadicEntrySize
import OAI.Optimization.LinearProgramming.Lattice.ShortSelectorCore
import OAI.Optimization.LinearProgramming.Lattice.QuerySize
import OAI.Optimization.LinearProgramming.Lattice.LLLRational

/-! The typed word accepted by the selector is polynomial in the public rounding parameters. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Selector
open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

private theorem signedSize (z : ℤ) : (intCode z).length = z.natAbs.size+3 := by
  simp [intCode,intData,prodCode,pairBits_length,boolCode,Nat.size_eq_bits_len]
  omega

theorem rationalSize (q : ℚ) : (ratCode q).length = 2*q.num.natAbs.size+q.den.size+7 := by
  simp [ratCode,prodCode,pairBits_length,signedSize,Nat.size_eq_bits_len]
  omega

theorem input_length {p : ℕ} (M k : ℕ) (u : Fin p → ℚ)
    (hu : ∀ i, (u i).num.natAbs.size ≤ k+1 ∧ (u i).den.size ≤ k+1) :
    (inputCode (M,List.ofFn u)).length ≤ 2*M.size+p*(6*k+22)+2 := by
  have he (i : Fin p) (_ : i∈List.finRange p) : (ratCode (u i)).length ≤ 3*k+10 := by
    rw [rationalSize]
    have h := hu i
    omega
  have hl : (vectorCode (List.ofFn u)).length ≤ p*(6*k+22)+1 := by
    unfold vectorCode
    rw [List.ofFn_eq_map]
    have h := listCode_length_map_bound ratCode u (List.finRange p) (3*k+10) he
    simpa only [List.length_finRange,show 2*(3*k+10)+2=6*k+22 by omega] using h
  simp only [inputCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

end Selector
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI

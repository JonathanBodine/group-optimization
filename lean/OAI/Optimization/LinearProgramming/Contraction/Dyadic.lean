import OAI.Optimization.LinearProgramming.Contract.AppAnalysis
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! ## Decoding the finite oracle's dyadic response words -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Contraction

open OracleSpec Contract

/-- Read a self-delimiting little-endian natural and return the unused suffix. -/
def readMagnitude : Word → Option (ℕ × Word)
  | false :: tail => some (0, tail)
  | true :: bit :: more => do
    let (n, tail) ← readMagnitude more
    return (Nat.bit bit n, tail)
  | _ => none

private theorem readMagnitude_frame (bits tail : Word) :
    readMagnitude (frame bits ++ tail) = some (bits.foldr Nat.bit 0, tail) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (do
      let (n, t) ← readMagnitude (frame bs ++ tail)
      pure (Nat.bit b n, t)) = some (Nat.bit b (bs.foldr Nat.bit 0), tail)
    rw [ih]
    rfl

private theorem bits_value (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

theorem readMagnitude_encodeNat (n : ℕ) (tail : Word) :
    readMagnitude (encodeNat n ++ tail) = some (n, tail) := by
  simpa [encodeNat, bits_value] using readMagnitude_frame n.bits tail

/-- Read the sign bit followed by a framed magnitude. -/
def readSigned : Word → Option (ℤ × Word)
  | [] => none
  | negative :: rest => do
    let (n, tail) ← readMagnitude rest
    return (if negative then -(n : ℤ) else (n : ℤ), tail)

theorem readSigned_word (z : ℤ) (tail : Word) :
    readSigned ((decide (z < 0) :: encodeNat z.natAbs) ++ tail) = some (z, tail) := by
  by_cases h : z < 0
  · simp [readSigned, h, readMagnitude_encodeNat, Int.ofNat_natAbs_of_nonpos h.le]
  · simp [readSigned, h, readMagnitude_encodeNat, Int.natAbs_of_nonneg (le_of_not_gt h)]

private theorem frame_length (xs : Word) : (frame xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (frame xs).length + 1 + 1 = 2*(xs.length+1) + 1
    omega

theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*n.size+1 := by
  simp [encodeNat, frame_length, Nat.size_eq_bits_len]

end Contraction
end LinearProgramming
end Optimization
end OAI

import OAI.Optimization.LinearProgramming.Lattice.OracleQuerySize
import OAI.Optimization.LinearProgramming.Contraction.Dyadic

/-! The sign-rounding algorithm's actual serial oracle packets and their total bit length. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open OracleSpec

/-- The coordinates of a query are signed integers in the repository's framed little-endian
format. The dimension is a parameter of the oracle. -/
abbrev signRowWord {p : ℕ} (row : Fin p → ℤ) : Word := Contract.bitApproximation row

private theorem signRowWord_succ {p : ℕ} (row : Fin (p+1) → ℤ) :
    signRowWord row = (decide (row 0 < 0) :: encodeNat (row 0).natAbs) ++
      signRowWord (fun i : Fin p ↦ row i.succ) := by
  simp [signRowWord, Contract.bitApproximation, List.ofFn_succ]

/-- Consume exactly `p` signed integer fields with a streaming decoder, returning unused bits. -/
def readSignRow : (p : ℕ) → Word → Option ((Fin p → ℤ) × Word)
  | 0, w => some (Fin.elim0, w)
  | p+1, w => do
    let (z, rest) ← Contraction.readSigned w
    let (zs, rest) ← readSignRow p rest
    return (Fin.cons z zs, rest)

theorem readSignRow_append {p : ℕ} (row : Fin p → ℤ) (suffix : Word) :
    readSignRow p (signRowWord row ++ suffix) = some (row, suffix) := by
  induction p with
  | zero =>
    change some (Fin.elim0, suffix) = some (row, suffix)
    rw [show Fin.elim0 = row from funext fun i ↦ i.elim0]
  | succ p ih =>
    rw [signRowWord_succ, List.append_assoc, readSignRow, Contraction.readSigned_word]
    simp [ih]
    exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

theorem signRowWord_length {p : ℕ} (row : Fin p → ℤ) :
    (signRowWord row).length = ∑ i, (2*(row i).natAbs.size + 2) := by
  induction p with
  | zero => simp [signRowWord, Contract.bitApproximation]
  | succ p ih =>
    rw [signRowWord_succ, List.length_append, List.length_cons, Contraction.encodeNat_length,
      ih, Fin.sum_univ_succ]

/-- All three replies of the sign oracle have two bits. -/
def signReply : Ordering → Word
  | .lt => [false, false]
  | .eq => [false, true]
  | .gt => [true, false]

def readSignReply : Word → Option Ordering
  | [false, false] => some .lt
  | [false, true] => some .eq
  | [true, false] => some .gt
  | _ => none

@[simp] theorem signReply_length (s : Ordering) : (signReply s).length = 2 := by cases s <;> rfl

/-- The oracle operates on the same `WordOracle` domain as the stack-machine specification.
Extra trailing bits, missing coordinates, and truncated frames receive an empty response. -/
def wordSignOracle {p : ℕ} (sign : (Fin p → ℤ) → Ordering) : WordOracle := fun _ w ↦
  match readSignRow p w with
  | some (a, []) => signReply (sign a)
  | _ => []

@[simp] theorem wordSignOracle_query {p : ℕ} (sign : (Fin p → ℤ) → Ordering)
    (past : Transcript) (row : Fin p → ℤ) :
    wordSignOracle sign past (signRowWord row) = signReply (sign row) := by
  have h := readSignRow_append row []
  rw [List.append_nil] at h
  simp [wordSignOracle, h]

end Lattice
end LinearProgramming
end Optimization
end OAI

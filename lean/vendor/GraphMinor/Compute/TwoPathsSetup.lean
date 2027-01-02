-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsFrameEdges
public import GraphMinor.Compute.Algorithm64
public import GraphMinor.Compute.TwoPathsNorm
public import GraphMinor.Compute.WhileRounds

/-!
# The first instance of the driver

Section 1.2 of Humeau and Pous (page 3) reduces the two disjoint paths problem on `G` with
terminals `s₁, t₁, s₂, t₂` to the question whether the cycle `T = s₁ s₂ t₁ t₂` is crossed in
`H₀ = G` plus the four edges of `T`. The program `setupProg` builds this first instance in the
memory of the driver from the input of `Shiloach80Statement` (the adjacency lists of `G` in arrays
`30`–`32`, the number `N` of vertices in register `30`, the terminals in registers `31`–`34`):

1. it empties the arrays of the frames and the heap, since the input may hold anything there;
2. it copies the lists of `G` into arrays `40`–`42` without the unused part of the input array
   `32` (`restrictGraphProg` with the set of all vertices), in `O(N² + M)` steps;
3. it lists the edges of `T` that `G` lacks (`frameEdgesProg`), builds the lists of `H₀` with
   `unionProg` and copies them into `40`–`42`;
4. it writes `T` into `aCyc` and allocates the heap, of `c_H (N + 1) (|aEnt| + 4N + 1)` entries.

`setup_exec` proves that the result is an instance in memory (`SolveAt`) with an empty stack.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

/-! ### Tools -/

/-- `wordSize` under a linear scaling of its argument (as `wordSize_le_of_le_mul` of
`Algorithm105.lean`). -/
theorem wordSize_le_of_le_mul' {c K M n : ℕ} (hM : M ≤ K * (n + 1)) :
    wordSize c M ≤ wordSize (c * (K + 3)) n := by
  have h1 : wordSize c M ≤ wordSize c (K * (n + 1)) := wordSize_mono_right c hM
  have hpow_K : K + 2 ≤ 2 ^ (K + 2) := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : K * (n + 1) + 2 ≤ (n + 2) * (K + 2) := by nlinarith
  have h3 : K * (n + 1) + 2 ≤ (n + 2) * 2 ^ (K + 2) :=
    le_trans h2 (Nat.mul_le_mul_left (n + 2) hpow_K)
  have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h4 : (n + 2) * 2 ^ (K + 2) < 2 ^ (Nat.log 2 (n + 2) + 1 + (K + 2)) := by
    calc (n + 2) * 2 ^ (K + 2) < 2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ (K + 2) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ (Nat.log 2 (n + 2) + 1 + (K + 2)) := (Nat.pow_add 2 _ (K + 2)).symm
  have hlog : Nat.log 2 (K * (n + 1) + 2) < Nat.log 2 (n + 2) + 1 + (K + 2) :=
    Nat.log_lt_of_lt_pow (by omega) (Nat.lt_of_le_of_lt h3 h4)
  have hlog_le : Nat.log 2 (K * (n + 1) + 2) + 1 ≤ (K + 3) * (Nat.log 2 (n + 2) + 1) := by
    nlinarith
  dsimp [wordSize] at h1 ⊢
  calc c * (Nat.log 2 (M + 2) + 1) ≤ c * (Nat.log 2 (K * (n + 1) + 2) + 1) := h1
    _ ≤ c * ((K + 3) * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul_left c hlog_le
    _ = c * (K + 3) * (Nat.log 2 (n + 2) + 1) := by ring

/-- A number at most `K (n + 1)` is a word when `w` is at least `wordSize (K + 3) n`. -/
theorem lt_two_pow_of_le_mul {K n V w : ℕ} (hV : V ≤ K * (n + 1))
    (hw : wordSize (K + 3) n ≤ w) : V < 2 ^ w := by
  have h1 : V < 2 ^ wordSize 1 V := lt_two_pow_wordSize_of_le le_rfl (by omega)
  have h2 : wordSize 1 V ≤ wordSize (1 * (K + 3)) n := wordSize_le_of_le_mul' hV
  rw [Nat.one_mul] at h2
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (h2.trans hw))

/-! ### The program -/

/-- Write the cycle `s₁ s₂ t₁ t₂` into `aCyc`. -/
def cycWrite : Cmd :=
  .seq (.alloc aCyc (.const 4)) (.seq (.write aCyc (.const 0) (.reg 31))
    (.seq (.write aCyc (.const 1) (.reg 33)) (.seq (.write aCyc (.const 2) (.reg 32))
      (.write aCyc (.const 3) (.reg 34)))))

end GraphMinor.Compute.TwoPaths

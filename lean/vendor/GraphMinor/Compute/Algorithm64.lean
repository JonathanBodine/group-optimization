-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Restrict

/-!
# GM XIII Algorithm (6.4): Finding a Clique Minor Model in Dense Graphs in Time `O(v²)`

This file formalizes Algorithm (6.4) of Robertson and Seymour, *Graph Minors. XIII. The Disjoint
Paths Problem*, pages 86–87:

> Let `p ≥ 1` be an integer.
> **(6.4) Algorithm.**
> *Input:* A non-null simple graph `G` with `|E(G)| ≥ 2^{p-3} |V(G)|`.
> *Output:* A model of `K_p` in `G`.
> *Running time:* `O(v²)`.

For a fixed parameter `p : ℕ`, we represent a model of `K_p` in `G : SimpleGraph (Fin n)` as `p`
pairwise disjoint, non-null, connected vertex subsets `sets : Fin p → Finset (Fin n)` such that
every pair of distinct sets is joined by an edge of `G` (`IsCliqueModel G p sets`).

When `p ≥ 2` (including `p ≥ 3` as in the paper), the Word RAM program `alg64EndToEndProg p`
follows Steps (1)–(4) of (6.4) directly:
- **Step (1) (`parseSubgraphProg`):** Reads `n = |V(G)|` from `inArr[0]`, sets
  `m_H = 2^{p-3} * n`, and runs the two-pass CSR parser on the first `m_H` edges of `G` in `inArr`
  to build the CSR representation of a spanning subgraph `H ≤ G` with `|E(H)| = 2^{p-3} |V(H)|` in
  arrays `(3, 4, 5)` in time `O(v)`.
- **Steps (2)–(3) (`alg64LoopUpTo`):** Initializes `Y_1 = V(H)` in array `17` and runs `p - 2`
  iterations (`0 ≤ t < p - 2`). In iteration `t` (corresponding to `i = t + 1`), it restricts `H`
  to `Y_{t+1}` into CSR arrays `(6, 7, 8)` via `restrictGraphProg`, calls `alg63CsrProg` with
  `k = 2^{p-3-t}`, copies the resulting connected set `X` from array `9` to array `18 + t` (forming
  `V(G_{t+1})`), and copies `extNeighborhood (restrictGraph H Y_{t+1}) X = N_H(X) ∩ Y_{t+1}` from
  array `10` to array `17` (forming `Y_{t+2}`), maintaining the Step (2) invariant `Alg64Step2Inv`.
- **Step (4) (`findEdgeInCsrProg` + `setSingletonBitSetProg` + `packBitSetsUpTo`):** Restricts `H`
  to `Y_{p-1}` in `(6, 7, 8)`, scans for an adjacent pair `u, v ∈ Y_{p-1}` in `H`, sets
  `V(G_{p-1}) = {u}` in array `18 + (p - 2)` and `V(G_p) = {v}` in array `18 + (p - 1)`, and packs
  the `p` bitsets in arrays `18 .. 18 + p - 1` into `outArr` (`O(v)`).

For `p = 0` and `p = 1`, trivial `O(v)` branches output `0` sets or `{0}` respectively, so
`algorithm_6_4` holds uniformly for every `p : ℕ`.
-/

@[expose] public section

namespace GraphMinor.Compute

open scoped BigOperators
open SimpleGraph

/-! ### Section 1: Clique Minor Models and Step (1) Spanning Subgraph Construction -/

/-! ### Section 2: Bitset Array Operations (`initUnivBitSetProg`, `copyBitSetProg`, `setSingletonBitSetProg`) -/

/-- Initialize array `a_Y` of length `r_n` to all `1`s (`IsBitSet Finset.univ a_Y`). -/
def initUnivBitSetProg (a_Y : Arr) (r_n r_i : Reg) : Cmd :=
  .seq (.alloc a_Y (.reg r_n))
    (.seq (.assign r_i (.const 0))
      (forUp r_i (.reg r_n) (.write a_Y (.reg r_i) (.const 1))))

theorem initUnivLoop_exec {w n : ℕ} (a_Y : ℕ) (r_n r_i : ℕ)
    (hne_reg : r_i ≠ r_n) (hw : 1 < 2 ^ w) (hn_w : n < 2 ^ w) :
    ∀ rem idx (_hrem : idx + rem = n) {s : State}
      (_hrn : s.regs r_n = n) (_hri : s.regs r_i = idx)
      (_hlen : (s.arrs a_Y).length = n)
      (_hones : ∀ (k : ℕ) (hk : k < idx), (s.arrs a_Y)[k]'(by omega) = 1),
      ∃ s' t,
        Exec w (forUp r_i (.reg r_n) (.write a_Y (.reg r_i) (.const 1))) s s' t ∧
        t ≤ 3 + 13 * rem ∧
        s'.arrs a_Y = List.replicate n 1 ∧
        (∀ a : Arr, a ≠ a_Y → s'.arrs a = s.arrs a) ∧
        (∀ r : Reg, r ≠ r_i → s'.regs r = s.regs r)
  | 0, idx, hrem, s, hrn, hri, hlen, hones => by
    have hidx_eq : idx = n := by omega
    subst hidx_eq
    have hcond : (Expr.op .lt (.reg r_i) (.reg r_n)).eval w s = some 0 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hri, hrn, hn_w, show 0 < 2 ^ w by omega]
    have harr_eq : s.arrs a_Y = List.replicate idx 1 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk₁ hk₂
        rw [List.length_replicate] at hk₂
        rw [List.getElem_replicate]
        exact hones k hk₂
    exact ⟨s, 3, .while_false hcond, by omega, harr_eq, fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, idx, hrem, s, hrn, hri, hlen, hones => by
    have hidx_lt : idx < n := by omega
    have hidx_w : idx < 2 ^ w := by omega
    have hidx1_w : idx + 1 < 2 ^ w := by omega
    have hcond : (Expr.op .lt (.reg r_i) (.reg r_n)).eval w s = some 1 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hri, hrn, hidx_w, hn_w, hidx_lt, hw]
    have hidx_len : idx < (s.arrs a_Y).length := by omega
    let s₁ := s.writeArr a_Y idx 1
    have hex₁ : Exec w (.write a_Y (.reg r_i) (.const 1)) s s₁ 3 :=
      .write (by simp [Expr.eval, checkWord, hri, hidx_w])
        (by simp [Expr.eval, checkWord, hw]) hidx_len
    let s₂ := s₁.setReg r_i (idx + 1)
    have hex₂ : Exec w (.assign r_i (.op .add (.reg r_i) (.const 1))) s₁ s₂ 4 :=
      .assign (by simp [s₁, Expr.eval, BinOp.eval, BinOp.raw, checkWord, hri, hidx_w, hidx1_w, hw])
    have hlen₂ : (s₂.arrs a_Y).length = n := by simp [s₂, s₁, hlen]
    have hones₂ : ∀ (k : ℕ) (hk : k < idx + 1), (s₂.arrs a_Y)[k]'(by omega) = 1 := by
      intro k hk
      simp only [s₂, s₁, State.setReg_arrs, State.writeArr_arrs_self]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · rw [List.getElem_set_ne (by omega)]
        exact hones k hlt
      · rw [List.getElem_set_self]
    rcases initUnivLoop_exec a_Y r_n r_i hne_reg hw hn_w rem (idx + 1) (by omega)
        (s := s₂)
        (by simp [s₂, s₁, State.setReg, hne_reg.symm, hrn])
        (by simp [s₂])
        hlen₂ hones₂ with
      ⟨s₃, t₃, hex₃, ht₃, harr₃, harr_ne₃, hreg₃⟩
    refine ⟨s₃, 3 + (3 + 4) + t₃, .while_true hcond one_ne_zero (.seq hex₁ hex₂) hex₃,
      by omega, harr₃,
      fun a ha => by rw [harr_ne₃ a ha]; simp [s₂, s₁, ha],
      fun r hr => by rw [hreg₃ r hr]; simp [s₂, s₁, State.setReg, hr]⟩

theorem initUnivBitSetProg_exec {w n : ℕ} (a_Y : ℕ) (r_n r_i : ℕ)
    (hne_reg : r_i ≠ r_n) (hw : 1 < 2 ^ w) (hn_w : n < 2 ^ w)
    {s : State} (hrn : s.regs r_n = n) :
    ∃ s' t,
      Exec w (initUnivBitSetProg a_Y r_n r_i) s s' t ∧
      t ≤ 6 + 14 * n ∧
      IsBitSet (Finset.univ : Finset (Fin n)) a_Y s' ∧
      (∀ a : Arr, a ≠ a_Y → s'.arrs a = s.arrs a) ∧
      (∀ r : Reg, r ≠ r_i → s'.regs r = s.regs r) := by
  let s₁ := s.setArr a_Y (List.replicate n 0)
  have hex₁ : Exec w (.alloc a_Y (.reg r_n)) s s₁ (1 + n) :=
    .alloc (by simp [Expr.eval, checkWord, hrn, hn_w])
  let s₂ := s₁.setReg r_i 0
  have hex₂ : Exec w (.assign r_i (.const 0)) s₁ s₂ 2 :=
    .assign (by simp [Expr.eval, checkWord, show 0 < 2 ^ w by omega])
  rcases initUnivLoop_exec a_Y r_n r_i hne_reg hw hn_w n 0 (by omega)
      (s := s₂)
      (by simp [s₂, s₁, State.setReg, hne_reg.symm, hrn])
      (by simp [s₂])
      (by simp [s₂, s₁])
      (fun _ hk => by omega) with
    ⟨s₃, t₃, hex₃, ht₃, harr₃, harr_ne₃, hreg₃⟩
  refine ⟨s₃, (1 + n) + (2 + t₃), .seq hex₁ (.seq hex₂ hex₃), by omega,
    IsBitSet.univ_of_replicate harr₃,
    fun a ha => by rw [harr_ne₃ a ha]; simp [s₂, s₁, ha],
    fun r hr => by rw [hreg₃ r hr]; simp [s₂, s₁, State.setReg, hr]⟩

/-! ### Section 3: Step (2) Invariant (`Alg64Step2Inv`) and Step (3)–(4) Graph-Theoretic Proofs -/

/-! ### Section 4: Step (3) Recursion (`alg64LoopUpTo`) and Step (4) Completion -/

/-! ### Section 5: Step (4) Edge Finder, Output Packer, and `gm13_algorithm_6_4` -/


/-! ### Section 6: In-Memory Subroutine `alg64InMemProg` for Algorithm (6.5) -/

end GraphMinor.Compute

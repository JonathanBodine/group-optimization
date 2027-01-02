-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pigeonhole
public import GraphMinor.Compute.BFS

/-!
# Vertex-Disjoint Paths by Augmenting Paths in the Word RAM Model

This file formalizes `k` rounds of augmenting-path search for vertex-disjoint paths between two
vertex sets `A, B ⊆ Fin n` in a finite simple graph `G : SimpleGraph (Fin n)` in time
`O(k (n + m))`:
- `ABWalk`, `PairwiseVertexDisjoint`, `IsABSeparator`, and the Menger separator duality bound
  `card_le_of_disjoint_walks_and_separator`: any `r` pairwise vertex-disjoint `A`-`B` walks and
  any `A`-`B` vertex separator `S` satisfy `r ≤ S.card`.
- The `2n`-vertex split residual network (`inNode`, `outNode`, `ResidualAdj`, `ResReachable`),
  exact characterization of residual BFS reachability (`mem_iff_resReachable`), and the residual
  cut certificate (`isABSeparator_used_of_no_target_reached`): when no `outNode b` (`b ∈ B`) is
  reachable in the residual network, the saturated vertices `{u | used u ≠ 0}` form an `A`-`B`
  vertex separator in `G`.
- Extraction of valid `G.Walk`s from the successor array encoding (`ValidPathState`, `IsSuccPath`,
  `walkOfSuccPath`).
- Word RAM programs `tryPushReg`, `initSourcesProg`, `resBfsStepProg`, `resBfsLoopProg`,
  `findTargetProg`, `augmentTraceProg`, and `disjointPathsProg` using a register-offset and
  array-offset discipline (`r_base + i`, `a_base + j`), with proved `O(k (n + m))` running time
  (`Triple.disjointPathsProg_spec`).
-/

@[expose] public section

namespace GraphMinor.Compute

/-! ### Section 1: `A`-`B` Walks, Vertex Disjointness, and Separator Duality -/

/-! ### Section 2: Split Residual Network and Separator Certificate -/

/-- The in-node `u⁻` (`u.1 < n`) of vertex `u : Fin n` in the `2n`-vertex split network. -/
def inNode {n : ℕ} (u : Fin n) : Fin (2 * n) :=
  ⟨u.1, by omega⟩

/-- The out-node `u⁺` (`u.1 + n < 2 * n`) of vertex `u : Fin n` in the `2n`-vertex split network. -/
def outNode {n : ℕ} (u : Fin n) : Fin (2 * n) :=
  ⟨u.1 + n, by omega⟩

@[simp]
theorem inNode_val {n : ℕ} (u : Fin n) : (inNode u).1 = u.1 := rfl

@[simp]
theorem outNode_val {n : ℕ} (u : Fin n) : (outNode u).1 = u.1 + n := rfl

/-- Directed adjacency relation of the `2n`-vertex split residual network for vertex-disjoint paths.
- From `inNode u` (`x.1 < n`):
  - If `used u = 0`, there is a forward internal edge to `outNode u` (`y.1 = x.1 + n`).
  - If `used u ≠ 0` and `pred u < n`, there is a backward edge to `outNode ⟨pred u, _⟩`
    (`y.1 = pred u + n`).
- From `outNode u` (`n ≤ x.1 < 2 * n`, where `u = x.1 - n`):
  - If `used u ≠ 0`, there is a backward internal edge to `inNode u` (`y.1 = x.1 - n`).
  - For every neighbor `v` of `u` in `G` with `v.1 ≠ succ u`, there is a forward edge to
    `inNode v` (`y.1 = v.1`). -/
def ResidualAdj {n : ℕ} (G : SimpleGraph (Fin n)) (used pred succ : Fin n → ℕ)
    (x y : Fin (2 * n)) : Prop :=
  if hx : x.1 < n then
    let u : Fin n := ⟨x.1, hx⟩
    if used u = 0 then
      y.1 = u.1 + n
    else
      pred u < n ∧ y.1 = pred u + n
  else
    let u : Fin n := ⟨x.1 - n, by omega⟩
    (used u ≠ 0 ∧ y.1 = u.1) ∨
      ∃ (hy : y.1 < n), y.1 ≠ succ u ∧ G.Adj u ⟨y.1, hy⟩

/-- Reachability in a directed graph `Adj` on `Fin (2 * n)` from an initial source set `S₀`. -/
def ResReachable {m : ℕ} (Adj : Fin m → Fin m → Prop) (S₀ : Set (Fin m)) (y : Fin m) : Prop :=
  ∃ x ∈ S₀, Relation.ReflTransGen Adj x y

/-! ### Section 3: Path Encoding and Walk Extraction from `a_succ` -/

/-! ### Section 4: Residual BFS Queue & `tryPushReg` Helper -/

/-- Queue, visited-array, and parent-array state during the `2n`-node residual BFS. -/
def ResQueueState {n : ℕ} (a_vis a_parent a_q : ℕ) (r_head r_tail : ℕ)
    (items : List ℕ) (headIdx : ℕ) (s : State) : Prop :=
  IsQueueHistory a_q r_head r_tail (2 * n) items headIdx s ∧
  items.Nodup ∧
  (∀ x ∈ items, x < 2 * n) ∧
  ∃ (hvis : (s.arrs a_vis).length = 2 * n) (hpar : (s.arrs a_parent).length = 2 * n),
    (∀ x : ℕ, (hx : x < 2 * n) →
      (((s.arrs a_vis)[x]'(by rw [hvis]; exact hx) ≠ 0 ↔ x ∈ items) ∧
       (s.arrs a_vis)[x]'(by rw [hvis]; exact hx) ≤ 1)) ∧
    (∀ x : ℕ, (hx : x < 2 * n) →
      (s.arrs a_parent)[x]'(by rw [hpar]; exact hx) < 2 * n)

/-- Helper command: if `a_vis[r_node] == 0`, mark `a_vis[r_node] := 1`, record
`a_parent[r_node] := r_par`, and push `r_node` onto the queue `a_q`. -/
def tryPushReg (a_vis a_parent a_q : Arr) (r_tail r_vis r_node r_par : Reg) : Cmd :=
  .seq (.assign r_vis (.read a_vis (.reg r_node)))
    (.ite (.reg r_vis)
      .skip
      (.seq (.write a_vis (.reg r_node) (.const 1))
        (.seq (.write a_parent (.reg r_node) (.reg r_par))
          (queuePush a_q r_tail (.reg r_node)))))

/-! ### Section 5: Residual BFS, Augmentation, and `disjointPathsProg` -/

/-- Potential weight of a split node `z : Fin (2 * n)` in the residual BFS. -/
def resNodeWeight {n : ℕ} (lists : Fin n → List ℕ) (z : Fin (2 * n)) : ℕ :=
  if h : z.1 < n then 44 else 51 + 31 * (lists ⟨z.1 - n, by omega⟩).length

/-- Embedding of `Fin n` as in-nodes `< n` in `Fin (2 * n)`. -/
def inEmb (n : ℕ) : Fin n ↪ Fin (2 * n) :=
  ⟨inNode, fun u v h => Fin.ext (by simpa [inNode] using congrArg Fin.val h)⟩

@[simp] theorem inEmb_val {n : ℕ} (u : Fin n) : (inEmb n u).1 = u.1 := rfl

/-- Embedding of `Fin n` as out-nodes `≥ n` in `Fin (2 * n)`. -/
def outEmb (n : ℕ) : Fin n ↪ Fin (2 * n) :=
  ⟨outNode, fun u v h => Fin.ext (by have := congrArg Fin.val h; dsimp [outNode] at this; omega)⟩

@[simp] theorem outEmb_val {n : ℕ} (u : Fin n) : (outEmb n u).1 = u.1 + n := rfl

theorem sum_resNodeWeight_univ {n : ℕ} (lists : Fin n → List ℕ) :
    (∑ z : Fin (2 * n), resNodeWeight lists z) = 95 * n + 31 * totalAdjEntries lists := by
  have hdisj : Disjoint (Finset.univ.map (inEmb n)) (Finset.univ.map (outEmb n)) := by
    rw [Finset.disjoint_left]
    intro z hzin hzout
    rcases Finset.mem_map.mp hzin with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp hzout with ⟨v, _, heq⟩
    have hval := congrArg Fin.val heq
    simp only [inEmb_val, outEmb_val] at hval
    have := u.2
    omega
  have hunion : (Finset.univ : Finset (Fin (2 * n))) =
      Finset.univ.map (inEmb n) ∪ Finset.univ.map (outEmb n) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases hz : z.1 < n
    · exact Or.inl ⟨⟨z.1, hz⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨z.1 - n, by omega⟩, Fin.ext (by simp [outEmb_val]; omega)⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have hsum_in : (∑ u : Fin n, resNodeWeight lists (inEmb n u)) = 44 * n := by
    have hcongr : ∀ u : Fin n, resNodeWeight lists (inEmb n u) = 44 := by
      intro u
      simp [resNodeWeight]
    simp [hcongr, mul_comm]
  have hsum_out : (∑ u : Fin n, resNodeWeight lists (outEmb n u)) =
      51 * n + 31 * totalAdjEntries lists := by
    have hcongr : ∀ u : Fin n, resNodeWeight lists (outEmb n u) = 51 + 31 * (lists u).length := by
      intro u
      have hnot_lt : ¬ (outEmb n u).1 < n := by
        simp only [outEmb_val]
        omega
      have hsub : (⟨(outEmb n u).1 - n, by omega⟩ : Fin n) = u := by
        ext
        simp [outEmb_val]
      simp only [resNodeWeight, hnot_lt, ↓reduceDIte, hsub]
    simp only [hcongr]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n 51, ← Finset.mul_sum, totalAdjEntries]
  omega

theorem sum_resNodeWeight_pop {n : ℕ} (lists : Fin n → List ℕ)
    {items extra : List ℕ} {headIdx : ℕ}
    (hno : items.Nodup) (hhead : headIdx < items.length) (hx : items[headIdx] < 2 * n) :
    resNodeWeight lists ⟨items[headIdx], hx⟩ +
      (∑ z ∈ Finset.univ \ listFinset (2 * n) ((items ++ extra).take (headIdx + 1)),
        resNodeWeight lists z) =
      ∑ z ∈ Finset.univ \ listFinset (2 * n) (items.take headIdx), resNodeWeight lists z := by
  rw [sdiff_listFinset_take_succ_append Finset.univ hhead hx]
  have hmem : (⟨items[headIdx], hx⟩ : Fin (2 * n)) ∈
      Finset.univ \ listFinset (2 * n) (items.take headIdx) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_listFinset_take_of_nodup hno hhead hx⟩
  exact Finset.add_sum_erase _ _ hmem

theorem sum_resNodeWeight_le_univ {n : ℕ} (lists : Fin n → List ℕ) (S : Finset (Fin (2 * n))) :
    (∑ z ∈ S, resNodeWeight lists z) ≤ 95 * n + 31 * totalAdjEntries lists := by
  calc
    (∑ z ∈ S, resNodeWeight lists z) ≤ ∑ z : Fin (2 * n), resNodeWeight lists z :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 95 * n + 31 * totalAdjEntries lists := sum_resNodeWeight_univ lists

/-! ### Target Search and Augmentation Along `a_parent` -/

end GraphMinor.Compute



-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import GraphMinor.Compute.CrossingOpsReplace

public import GraphMinor.Compute.CrossingCleanSearch
public import GraphMinor.Compute.CrossingFlow
import GraphMinor.Crossing.CutSec3
import GraphMinor.Crossing.CutSec4

/-!
# The Initial Cleaning Program of the Crossing Extractor (Section 4)

Section 4 of `docs/crossing/crossing_extractor.tex`:
"First we discard the components of $G$ that do not contain $C$, since they cannot contain a
$C$-path. We start with the instance $(K,D)$, where $K$ is the component of $G$ that contains $C$,
and $D=C$.

Then we process the vertices of $K$ that are not on $C$ in any fixed order, skipping vertices that
have already been deleted. For each such vertex $v$ that is still present:
1. In $K+x$, run the bounded-flow computation asking for four paths from $v$ to $x$.
2. If it succeeds, continue with the next vertex.
3. Otherwise, obtain a separator $S$ of size at most three.
4. Find the component $A$ of $K-S$ that contains $v$.
5. Replace $A$ by the clique on its actual neighborhood $N_K(A)$, using Lemma 1."

This file implements `initialCleaningProg` and proves
`initialCleaningRecProgClaim_of (hR : ReplaceRecProgClaim) : InitialCleaningRecProgClaim`,
using `boundedFlowProgLeClaim_proved` for the bounded-flow queries and the combinatorial theorems
of `CutSec3.lean` and `CutSec4.lean`.
-/

@[expose] public section

namespace GraphMinor.Compute.Crossing

open Classical SimpleGraph GraphMinor.Crossing

/-! ### Word-size and array-frame helpers shared with restoration -/

/-- Scaling the size parameter by at most `4` increases `wordSize` by a factor of at most `3`. -/
theorem wordSize_le_of_le_four_mul (c : ℕ) {X Y : ℕ} (h : X ≤ 4 * Y) :
    wordSize c X ≤ wordSize (3 * c) Y := by
  let L := Nat.log 2 (Y + 2) + 1
  have hYL : Y + 2 < 2 ^ L := lt_two_pow_log_succ Y
  have h1L : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hX2 : X + 2 < 2 ^ (L + 2) := by
    rw [Nat.pow_add]
    change X + 2 < 2 ^ L * 4
    omega
  have hpow : 2 ^ (L + 2) ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog : Nat.log 2 (X + 2) < 3 * L :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_lt_of_le hX2 hpow)
  have hle : Nat.log 2 (X + 2) + 1 ≤ 3 * L := by omega
  calc wordSize c X = c * (Nat.log 2 (X + 2) + 1) := rfl
    _ ≤ c * (3 * L) := Nat.mul_le_mul_left c hle
    _ = wordSize (3 * c) Y := by unfold wordSize; ring

/-- Word-size bounds for subprograms called on an intermediate graph `K` with
`instSize N K ≤ 4 * instSize N G`. -/
theorem wordSize_subprog_bounds {c_F c_R N L_mult rec_len w : ℕ}
    {G K : SimpleGraph (Fin N)}
    (hK : instSize N K ≤ 4 * instSize N G)
    (hw : wordSize (3 * c_F + 3 * c_R + 5) ((L_mult + 1) * instSize N G + rec_len) ≤ w) :
    wordSize c_F (instSize N K) ≤ w ∧
      wordSize c_R (instSize N K + rec_len) ≤ w ∧
      4 * instSize N K + 4 < 2 ^ w ∧
      L_mult + 1 < 2 ^ w ∧
      1 < 2 ^ w ∧
      N < 2 ^ w := by
  set Y := (L_mult + 1) * instSize N G + rec_len
  have hsz_pos : 0 < instSize N G := instSize_pos N G
  have hN_lt_sz : N < instSize N G := le_instSize_self N G
  have h1L_mult : instSize N G ≤ (L_mult + 1) * instSize N G := by
    simpa using Nat.mul_le_mul_right (instSize N G) (show 1 ≤ L_mult + 1 by omega)
  have hsz_le_Y : instSize N G ≤ Y := by omega
  have hL_le_Y : L_mult + 1 ≤ Y := by
    have : (L_mult + 1) * 1 ≤ (L_mult + 1) * instSize N G :=
      Nat.mul_le_mul_left _ hsz_pos
    omega
  have hK_le : instSize N K ≤ 4 * Y := by omega
  have hKrec_le : instSize N K + rec_len ≤ 4 * Y := by omega
  have hw_F : wordSize c_F (instSize N K) ≤ w :=
    le_trans (wordSize_le_of_le_four_mul c_F hK_le)
      (le_trans (wordSize_mono_left (by omega) Y) hw)
  have hw_R : wordSize c_R (instSize N K + rec_len) ≤ w :=
    le_trans (wordSize_le_of_le_four_mul c_R hKrec_le)
      (le_trans (wordSize_mono_left (by omega) Y) hw)
  have hw_5 : wordSize 5 Y ≤ w :=
    le_trans (wordSize_mono_left (by omega) Y) hw
  let L := Nat.log 2 (Y + 2) + 1
  have hYL : Y + 2 < 2 ^ L := lt_two_pow_log_succ Y
  have h1L : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have h16 : 4 * instSize N K + 4 < 2 ^ (L + 4) := by
    rw [Nat.pow_add]
    change 4 * instSize N K + 4 < 2 ^ L * 16
    omega
  have hpow5 : 2 ^ (L + 4) ≤ 2 ^ wordSize 5 Y := by
    unfold wordSize
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_w : 2 ^ wordSize 5 Y ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw_5
  have h4K : 4 * instSize N K + 4 < 2 ^ w := lt_of_lt_of_le h16 (le_trans hpow5 hpow_w)
  have hpowL : 2 ^ L ≤ 2 ^ (L + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hYw : Y + 2 < 2 ^ w := lt_of_lt_of_le hYL (le_trans hpowL (le_trans hpow5 hpow_w))
  refine ⟨hw_F, hw_R, h4K, by omega, by omega, by omega⟩

/-- From `K.edgeSet.ncard + 3 * S_cur.card ≤ G.edgeSet.ncard + 3 * S.card`, we get
`K.edgeSet.ncard ≤ G.edgeSet.ncard + 3 * N` and `instSize N K ≤ 4 * instSize N G`. -/
theorem instSize_le_four_mul_of_edge_pot {N : ℕ} {G K : SimpleGraph (Fin N)}
    {S S_cur : Finset (Fin N)}
    (hpot : K.edgeSet.ncard + 3 * S_cur.card ≤ G.edgeSet.ncard + 3 * S.card) :
    K.edgeSet.ncard ≤ G.edgeSet.ncard + 3 * N ∧ instSize N K ≤ 4 * instSize N G := by
  have hScard : S.card ≤ N := by
    have := Finset.card_le_univ S
    simpa using this
  unfold instSize
  omega

/-- `flowVerts S N` excludes no vertex and equals `apexVerts S`. -/
theorem flowVerts_self {N : ℕ} (S : Finset (Fin N)) :
    flowVerts S N = apexVerts (S : Set (Fin N)) := by
  simp [flowVerts]

/-- `flowVerts S v.val` excludes `some v` and equals `restoreVerts S v`. -/
theorem flowVerts_val {N : ℕ} (S : Finset (Fin N)) (v : Fin N) :
    flowVerts S v.val = restoreVerts (S : Set (Fin N)) v := by
  simp [flowVerts, v.isLt, restoreVerts]

/-- Every element of `a.list` is below `a_base` when `ArrsOk (a.list ++ rest) a_base`. -/
theorem mem_instArrs_lt_of_arrsOk {a : InstArrs} {rest : List ℕ} {a_base x : ℕ}
    (h : ArrsOk (a.list ++ rest) a_base) (hx : x ∈ a.list) : x < a_base :=
  h.2 x (List.mem_append_left _ hx)

/-- No `a_base + d` belongs to `a.list` when `ArrsOk (a.list ++ rest) a_base`. -/
theorem add_not_mem_instArrs_of_arrsOk {a : InstArrs} {rest : List ℕ} {a_base d : ℕ}
    (h : ArrsOk (a.list ++ rest) a_base) : a_base + d ∉ a.list := by
  intro hm
  have := mem_instArrs_lt_of_arrsOk h hm
  omega

/-- `ArrsOk` for `a.list ++ [a_base, a_base + 1]` below `a_base + 10`. -/
theorem arrsOk_flow_of_arrsOk {a : InstArrs} {rest : List ℕ} {a_base : ℕ}
    (h : ArrsOk (a.list ++ rest) a_base) :
    ArrsOk (a.list ++ [a_base, a_base + 1]) (a_base + 10) := by
  have hnd_a : a.list.Nodup := (List.nodup_append.mp h.1).1
  refine ⟨List.nodup_append.mpr ⟨hnd_a, by simp, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
  · have hx_lt := mem_instArrs_lt_of_arrsOk h hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · have := mem_instArrs_lt_of_arrsOk h hx; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega

/-- `ArrsOk` for `a.list ++ [a_base + 2, a_base + 3, a_base + 4, a_rec]` below `a_base + 10`. -/
theorem arrsOk_repl_of_arrsOk {a : InstArrs} {a_rec a_base : ℕ}
    (h : ArrsOk (a.list ++ [a_rec]) a_base) :
    ArrsOk (a.list ++ [a_base + 2, a_base + 3, a_base + 4, a_rec]) (a_base + 10) := by
  obtain ⟨hnd_a, _, hdisj⟩ := List.nodup_append.mp h.1
  have hrec_lt : a_rec < a_base := h.2 a_rec (by simp)
  have hrec_not_a : a_rec ∉ a.list := fun hm => hdisj a_rec hm a_rec (by simp) rfl
  have hnd_right : ([a_base + 2, a_base + 3, a_base + 4, a_rec] : List ℕ).Nodup := by
    simp; omega
  refine ⟨List.nodup_append.mpr ⟨hnd_a, hnd_right, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
  · have hx_lt := mem_instArrs_lt_of_arrsOk h hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact hrec_not_a (hxy ▸ hx)
  · rcases List.mem_append.mp hx with hx | hx
    · have := mem_instArrs_lt_of_arrsOk h hx; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- Shrink the lower bounds of `KeepsBelow`. -/
theorem KeepsBelow.le {r₁ r₂ a₁ a₂ : ℕ} {R A : List ℕ} {s₀ s₁ : State}
    (hr : r₁ ≤ r₂) (ha : a₁ ≤ a₂) (h : KeepsBelow r₂ a₂ R A s₀ s₁) :
    KeepsBelow r₁ a₁ R A s₀ s₁ :=
  ⟨fun r hlt hnr => h.1 r (lt_of_lt_of_le hlt hr) hnr,
   fun a hlt hna => h.2 a (lt_of_lt_of_le hlt ha) hna⟩

/-- `s.arrs a.alive` as a `List.ofFn` over `x ∈ (S : Set (Fin N))` with classical decidability. -/
theorem alive_eq_ofFn_mem {N : ℕ} {a : InstArrs} {G : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} {D : List (Fin N)} {s : State} (h : IsInstanceAt a G S D s) :
    s.arrs a.alive =
      List.ofFn (fun x : Fin N => @ite ℕ (x ∈ (S : Set (Fin N))) (propDecidable _) 1 0) := by
  convert h.2.1

/-- `singleSrcProg_exec` with `ℕ`-typed array/register indices so `omega` handles `a ≠ a_v`. -/
theorem singleSrcProg_exec_nat {w N : ℕ} (a_v r_v : ℕ) (v : Fin N) {s : State}
    (hrv : s.regs r_v = v.1) (hw : 1 < 2 ^ w) (hN : N < 2 ^ w) :
    ∃ s' t, Exec w (singleSrcProg a_v r_v) s s' t ∧
      t ≤ 5 ∧
      s'.arrs a_v = [v].map Fin.val ∧
      (∀ a : ℕ, a ≠ a_v → s'.arrs a = s.arrs a) ∧
      s'.regs = s.regs :=
  singleSrcProg_exec a_v r_v v hrv hw hN

/-! ### Phase 1: Discarding components not containing the cycle -/

/-- Reachability monotonicity under subgraph and vertex-set inclusion. -/
theorem ReachIn.mono_graph_set {V : Type*} {G₁ G₂ : SimpleGraph V} {T₁ T₂ : Set V} {a b : V}
    (hG : G₁ ≤ G₂) (hT : T₁ ⊆ T₂) (h : ReachIn G₁ T₁ a b) : ReachIn G₂ T₂ a b := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.mapLe hG, fun y hy => hT (hp y ?_)⟩
  simpa [Walk.mapLe, Walk.support_map] using hy

/-- Replacing a set `A` with empty boundary gives a subgraph of the original graph. -/
theorem replaceGraph_empty_le {V : Type*} (K : SimpleGraph V) (A : Set V) :
    replaceGraph K A ∅ ≤ K := by
  intro a b hadj
  rcases hadj with ⟨h, _, _⟩ | ⟨ha, _, _⟩
  · exact h
  · simp at ha

/-- Allocating an empty array `a_bd` of length `0` gives `IsSetListAt a_bd ∅`. -/
theorem alloc_empty_isSetListAt {w N : ℕ} (a_bd : Arr) (s : State) (hw : 0 < 2 ^ w) :
    let s' := s.setArr a_bd []
    Exec w (.alloc a_bd (.const 0)) s s' 1 ∧
      IsSetListAt a_bd (∅ : Set (Fin N)) s' := by
  refine ⟨.alloc (m := 0) (eval_const hw), [], List.nodup_nil, ?_, by simp⟩
  intro y; simp

/-- Discard the component `A = {y | ReachIn K S v y}` of `v` using `P_repl` with empty boundary. -/
def phase1DiscardProg (a : InstArrs) (a_del a_bd a_rep a_v a_rch a_que : Arr)
    (P_repl : Cmd) (r_v r_sub : Reg) : Cmd :=
  .seq (singleSrcProg a_v r_v)
    (.seq (reachSearchProg a a.alive a_v a_rch a_del a_que r_sub)
      (.seq (reachSearchProg a a.alive a_v a_rch a_rep a_que r_sub)
        (.seq (.alloc a_bd (.const 0))
          P_repl)))

/-- One step of the Phase 1 loop for vertex `r_v`. -/
def phase1BodyProg (a : InstArrs) (a_del a_bd a_rep a_rch_cyc a_v a_rch a_que : Arr)
    (P_repl : Cmd) (r_v r_tmp r_sub : Reg) : Cmd :=
  .seq (.assign r_tmp (.read a.alive (.reg r_v)))
    (.ite (.op .eq (.reg r_tmp) (.const 1))
      (.seq (.assign r_tmp (.read a_rch_cyc (.reg r_v)))
        (.ite (.op .eq (.reg r_tmp) (.const 0))
          (phase1DiscardProg a a_del a_bd a_rep a_v a_rch a_que P_repl r_v r_sub)
          .skip))
      .skip)

/-- Full Phase 1 program: find all vertices reachable from `D` in `G[S]`, then loop over
`v = 0 .. N - 1` and discard any component not reachable from `D`. -/
def phase1Prog (a : InstArrs) (a_base : Arr) (P_repl : Cmd) (r_base : Reg) : Cmd :=
  let a_del := a_base + 2
  let a_bd := a_base + 3
  let a_rep := a_base + 4
  let a_rch_cyc := a_base + 5
  let a_v := a_base + 7
  let a_rch := a_base + 8
  let a_que := a_base + 9
  let r_N := r_base
  let r_v := r_base + 1
  let r_tmp := r_base + 2
  let r_sub := r_base + 3
  .seq (reachSearchProg a a.alive a.cyc a_rch_cyc a_del a_que r_sub)
    (.seq (.assign r_N (.len a.alive))
      (.seq (.assign r_v (.const 0))
        (forUp r_v (.reg r_N)
          (phase1BodyProg a a_del a_bd a_rep a_rch_cyc a_v a_rch a_que
            P_repl r_v r_tmp r_sub))))

/-! ### Phase 2: Processing off-cycle vertices with 4-path bounded-flow queries -/

/-- Replace the component `A = {y | ReachIn K (S \ X₀) v y}` by the clique on `nbhd K A`. -/
def phase2ReplaceProg (a : InstArrs) (a_sep a_del a_bd a_rep a_allow a_v a_rch a_que : Arr)
    (P_repl : Cmd) (r_v r_sub : Reg) : Cmd :=
  .seq (allowMinusSepProg a a_sep a_allow r_sub)
    (.seq (singleSrcProg a_v r_v)
      (.seq (reachSearchProg a a_allow a_v a_rch a_del a_que r_sub)
        (.seq (reachSearchProg a a_allow a_v a_rch a_rep a_que r_sub)
          (.seq (filterSepToBdProg a a_sep a_rch a_bd a_que r_sub)
            P_repl))))

/-- Run the 4-path bounded-flow query from `r_v` to `x` (with `ow = N`), and on failure run
`phase2ReplaceProg`. -/
def phase2FlowAndReplaceProg (a : InstArrs)
    (a_sep a_del a_bd a_rep a_allow a_v a_rch a_que : Arr)
    (P_flow P_repl : Cmd) (r_N r_v r_sub : Reg) : Cmd :=
  .seq (.assign r_sub (.reg r_v))
    (.seq (.assign (r_sub + 1) (.const 4))
      (.seq (.assign (r_sub + 2) (.reg r_N))
        (.seq P_flow
          (.ite (.op .eq (.reg r_sub) (.const 0))
            (phase2ReplaceProg a a_sep a_del a_bd a_rep a_allow a_v a_rch a_que
              P_repl r_v r_sub)
            .skip))))

/-- One step of the Phase 2 loop for vertex `r_v`. -/
def phase2BodyProg (a : InstArrs)
    (a_sep a_del a_bd a_rep a_rch_cyc a_allow a_v a_rch a_que : Arr)
    (P_flow P_repl : Cmd) (r_N r_v r_tmp r_sub : Reg) : Cmd :=
  .seq (.assign r_tmp (.read a.alive (.reg r_v)))
    (.ite (.op .eq (.reg r_tmp) (.const 1))
      (.seq (.assign r_tmp (.read a_rch_cyc (.reg r_v)))
        (.ite (.op .eq (.reg r_tmp) (.const 0))
          (phase2FlowAndReplaceProg a a_sep a_del a_bd a_rep a_allow a_v a_rch a_que
            P_flow P_repl r_N r_v r_sub)
          .skip))
      .skip)

/-- Full Phase 2 program: build the indicator of `D` in `a_rch_cyc`, then loop over
`v = 0 .. N - 1`. -/
def phase2Prog (a : InstArrs) (a_base : Arr) (P_flow P_repl : Cmd) (r_base : Reg) : Cmd :=
  let a_sep := a_base
  let a_del := a_base + 2
  let a_bd := a_base + 3
  let a_rep := a_base + 4
  let a_rch_cyc := a_base + 5
  let a_allow := a_base + 6
  let a_v := a_base + 7
  let a_rch := a_base + 8
  let a_que := a_base + 9
  let r_N := r_base
  let r_v := r_base + 1
  let r_tmp := r_base + 2
  let r_sub := r_base + 3
  .seq (allowFromListProg a a.cyc a_rch_cyc r_sub)
    (.seq (.assign r_N (.len a.alive))
      (.seq (.assign r_v (.const 0))
        (forUp r_v (.reg r_N)
          (phase2BodyProg a a_sep a_del a_bd a_rep a_rch_cyc a_allow a_v a_rch a_que
            P_flow P_repl r_N r_v r_tmp r_sub))))

/-- Complete initial cleaning program: Phase 1 followed by Phase 2. -/
def initialCleaningProg (a : InstArrs) (a_base : Arr) (P_flow P_repl : Cmd) (r_base : Reg) : Cmd :=
  .seq (phase1Prog a a_base P_repl r_base)
    (phase2Prog a a_base P_flow P_repl r_base)

end GraphMinor.Compute.Crossing

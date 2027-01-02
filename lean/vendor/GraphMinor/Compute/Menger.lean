-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.MengerAugment

/-!
# End-to-End Menger Disjoint Paths Algorithm in the Word RAM Model

This file completes the Word RAM implementation and verification of Menger's vertex-disjoint
`A`–`B` paths algorithm (`disjointPaths_computesInTime`), joining:
1. Flat input parsing (`parseGraphProg` and `readSliceProg`) from `inArr` in `O(n + m)` time.
2. Up to `k` augmenting rounds (`mengerLoopRegProg`), each running residual BFS and either
   augmenting the `A`–`B` path system (`augmentTraceRegProg`) or terminating early when no
   `b ∈ B` is reachable in the residual graph.
3. Output serialization to `outArr` (`writePathSystemOutProg` / `writeResCutOutProg`) and pure
   decoding (`decDisjointPathsOut`) into either `k` pairwise vertex-disjoint simple `A`–`B` paths
   in `G` or an `A`–`B` vertex separator of size `< k`.
-/

@[expose] public section

namespace GraphMinor.Compute

/-! ### Section 1: Initializing the Empty Path System (`initPathSystemRegProg`) -/

/-- Initialize `(a_used, a_pred, a_succ) = (a_base, a_base + 1, a_base + 2)` to represent the empty
path system (`used = 0`, `pred = n`, `succ = n`). -/
def initPathSystemRegBody (a_base : Arr) (r_base : Reg) : Cmd :=
  .seq (.write (a_base + 1) (.reg (r_base + 3)) (.reg (r_base + 12)))
    (.write (a_base + 2) (.reg (r_base + 3)) (.reg (r_base + 12)))

def initPathSystemRegProg (a_base : Arr) (r_base : Reg) : Cmd :=
  .seq (.alloc a_base (.reg (r_base + 12)))
    (.seq (.alloc (a_base + 1) (.reg (r_base + 12)))
      (.seq (.alloc (a_base + 2) (.reg (r_base + 12)))
        (.seq (.assign (r_base + 3) (.const 0))
          (forUp (r_base + 3) (.reg (r_base + 12)) (initPathSystemRegBody a_base r_base)))))

theorem initPathSystemRegLoop_exec {w n k_goal : ℕ} (a_base r_base : ℕ)
    (hw : 1 < 2 ^ w) (hn_w : n < 2 ^ w)
    (rem k : ℕ) (hrem : k + rem = n) {s : State}
    (hconst : ConstRegs n k_goal r_base s)
    (hused : s.arrs a_base = List.replicate n 0)
    (hpred : s.arrs (a_base + 1) = List.replicate k n ++ List.replicate (n - k) 0)
    (hsucc : s.arrs (a_base + 2) = List.replicate k n ++ List.replicate (n - k) 0)
    (hrk : s.regs (r_base + 3) = k) :
    ∃ s' t,
      Exec w (forUp (r_base + 3) (.reg (r_base + 12)) (initPathSystemRegBody a_base r_base)) s s' t ∧
      t ≤ 3 + 13 * rem ∧
      ConstRegs n k_goal r_base s' ∧
      s'.arrs a_base = List.replicate n 0 ∧
      s'.arrs (a_base + 1) = List.replicate n n ∧
      s'.arrs (a_base + 2) = List.replicate n n ∧
      (∀ a < a_base, s'.arrs a = s.arrs a) ∧
      (∀ r ≥ r_base + 12, s'.regs r = s.regs r) := by
  have h0_w : 0 < 2 ^ w := by omega
  induction rem generalizing k s with
  | zero =>
    have hk_eq : k = n := by omega
    rw [hk_eq] at hrk hpred hsucc
    have hcond : (Expr.op .lt (.reg (r_base + 3)) (.reg (r_base + 12))).eval w s = some 0 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hrk, hconst.1, hn_w, h0_w]
    refine ⟨s, 3, .while_false hcond, by omega, hconst, hused, ?_, ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
    · simpa using hpred
    · simpa using hsucc
  | succ rem ih =>
    have hk_lt : k < n := by omega
    have hk_w : k < 2 ^ w := by omega
    have hcond : (Expr.op .lt (.reg (r_base + 3)) (.reg (r_base + 12))).eval w s = some 1 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hrk, hconst.1, hk_w, hn_w, hk_lt, hw]
    have hpred_len : (s.arrs (a_base + 1)).length = n := by
      rw [hpred, List.length_append, List.length_replicate, List.length_replicate]; omega
    have hsucc_len : (s.arrs (a_base + 2)).length = n := by
      rw [hsucc, List.length_append, List.length_replicate, List.length_replicate]; omega
    let s₁ := s.writeArr (a_base + 1) k n
    have hex₁ : Exec w (.write (a_base + 1) (.reg (r_base + 3)) (.reg (r_base + 12))) s s₁ 3 :=
      .write (by simp [Expr.eval, checkWord, hrk, hk_w])
        (by simp [Expr.eval, checkWord, hconst.1, hn_w]) (by rw [hpred_len]; exact hk_lt)
    let s₂ := s₁.writeArr (a_base + 2) k n
    have hex₂ : Exec w (.write (a_base + 2) (.reg (r_base + 3)) (.reg (r_base + 12))) s₁ s₂ 3 :=
      .write (by simp [s₁, Expr.eval, checkWord, hrk, hk_w])
        (by simp [s₁, Expr.eval, checkWord, hconst.1, hn_w])
        (by simp [s₁, hsucc_len, hk_lt])
    let s₃ := s₂.setReg (r_base + 3) (k + 1)
    have hex_inc : Exec w (.assign (r_base + 3) (.op .add (.reg (r_base + 3)) (.const 1))) s₂ s₃ 4 :=
      .assign (by
        simp [s₂, s₁, Expr.eval, BinOp.eval, BinOp.raw, checkWord, hrk, hk_w, hw,
          show k + 1 < 2 ^ w by omega])
    have hrep_step : (List.replicate k n ++ List.replicate (n - k) 0).set k n =
        List.replicate (k + 1) n ++ List.replicate (n - (k + 1)) 0 := by
      rw [List.set_append_right _ _ (by simp)]
      have hsub0 : k - (List.replicate k n).length = 0 := by simp
      have hrep : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub0, hrep, List.replicate_succ, List.set_cons_zero]
      rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
    have hpred₃ : s₃.arrs (a_base + 1) =
        List.replicate (k + 1) n ++ List.replicate (n - (k + 1)) 0 := by
      simp [s₃, s₂, s₁, hpred, hrep_step]
    have hsucc₃ : s₃.arrs (a_base + 2) =
        List.replicate (k + 1) n ++ List.replicate (n - (k + 1)) 0 := by
      simp [s₃, s₂, s₁, hsucc, hrep_step]
    have hused₃ : s₃.arrs a_base = List.replicate n 0 := by
      simp [s₃, s₂, s₁, hused]
    have hreg₃ : ∀ r ≥ r_base + 12, s₃.regs r = s.regs r := by
      intro r hr
      simp [s₃, s₂, s₁, State.setReg, show (r : Reg) ≠ r_base + 3 by omega]
    have hconst₃ : ConstRegs n k_goal r_base s₃ :=
      hconst.of_regs_eq (hreg₃ _ (by omega)) (hreg₃ _ (by omega)) (hreg₃ _ (by omega))
    rcases ih (k + 1) (by omega) hconst₃ hused₃ hpred₃ hsucc₃ (by simp [s₃]) with
      ⟨s₄, t₄, hex₄, ht₄, hconst₄, hused₄, hpred₄, hsucc₄, harr₄, hreg₄⟩
    refine ⟨s₄, 3 + ((3 + 3) + 4) + t₄,
      .while_true hcond (by omega) (.seq (.seq hex₁ hex₂) hex_inc) hex₄,
      by omega, hconst₄, hused₄, hpred₄, hsucc₄,
      fun a ha => by
        rw [harr₄ a ha]
        have hne2 : (a : Arr) ≠ a_base + 2 := by omega
        have hne1 : (a : Arr) ≠ a_base + 1 := by omega
        simp [s₃, s₂, s₁, hne2, hne1],
      fun r hr => by rw [hreg₄ r hr, hreg₃ r hr]⟩

theorem initPathSystemRegProg_exec {w n k_goal : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (a_base r_base : ℕ)
    (hw : 1 < 2 ^ w) (hn_w : n < 2 ^ w)
    {s : State}
    (hconst : ConstRegs n k_goal r_base s) :
    ∃ s' t,
      Exec w (initPathSystemRegProg a_base r_base) s s' t ∧
      t ≤ 16 * n + 10 ∧
      ConstRegs n k_goal r_base s' ∧
      PathSystemState G A B a_base (fun _ => 0) (fun _ => n) (fun _ => n) s' ∧
      (pathStarts (n := n) (fun _ => 0) (fun _ => n)).card = 0 ∧
      (∀ a < a_base, s'.arrs a = s.arrs a) ∧
      (∀ r ≥ r_base + 12, s'.regs r = s.regs r) := by
  have h0_w : 0 < 2 ^ w := by omega
  have heval_n : (Expr.reg (r_base + 12)).eval w s = some n := by
    simp [Expr.eval, checkWord, hconst.1, hn_w]
  let s₁ := s.setArr a_base (List.replicate n 0)
  have hex₁ : Exec w (.alloc a_base (.reg (r_base + 12))) s s₁ (1 + n) := .alloc heval_n
  let s₂ := s₁.setArr (a_base + 1) (List.replicate n 0)
  have hex₂ : Exec w (.alloc (a_base + 1) (.reg (r_base + 12))) s₁ s₂ (1 + n) :=
    .alloc (by simp [s₁, Expr.eval, checkWord, hconst.1, hn_w])
  let s₃ := s₂.setArr (a_base + 2) (List.replicate n 0)
  have hex₃ : Exec w (.alloc (a_base + 2) (.reg (r_base + 12))) s₂ s₃ (1 + n) :=
    .alloc (by simp [s₂, s₁, Expr.eval, checkWord, hconst.1, hn_w])
  let s₄ := s₃.setReg (r_base + 3) 0
  have hex₄ : Exec w (.assign (r_base + 3) (.const 0)) s₃ s₄ 2 :=
    .assign (by simp [Expr.eval, checkWord, h0_w])
  have hreg₄ : ∀ r ≥ r_base + 12, s₄.regs r = s.regs r := by
    intro r hr
    simp [s₄, s₃, s₂, s₁, State.setReg, show (r : Reg) ≠ r_base + 3 by omega]
  have hconst₄ : ConstRegs n k_goal r_base s₄ :=
    hconst.of_regs_eq (hreg₄ _ (by omega)) (hreg₄ _ (by omega)) (hreg₄ _ (by omega))
  have hused₄ : s₄.arrs a_base = List.replicate n 0 := by
    simp [s₄, s₃, s₂, s₁]
  have hpred₄ : s₄.arrs (a_base + 1) = List.replicate 0 n ++ List.replicate (n - 0) 0 := by
    simp [s₄, s₃, s₂]
  have hsucc₄ : s₄.arrs (a_base + 2) = List.replicate 0 n ++ List.replicate (n - 0) 0 := by
    simp [s₄, s₃]
  rcases initPathSystemRegLoop_exec a_base r_base hw hn_w n 0 (by omega)
      hconst₄ hused₄ hpred₄ hsucc₄ (by simp [s₄]) with
    ⟨s₅, t₅, hex₅, ht₅, hconst₅, hused₅, hpred₅, hsucc₅, harr₅, hreg₅⟩
  have harrs₅ : IsPathSystemArrs (n := n) a_base (fun _ => 0) (fun _ => n) (fun _ => n) s₅ := by
    refine ⟨by simp [hused₅], by simp [hpred₅], by simp [hsucc₅],
      fun u => by simp [hused₅], fun u => by simp [hpred₅], fun u => by simp [hsucc₅]⟩
  have hstarts0 : pathStarts (n := n) (fun _ => 0) (fun _ => n) = ∅ := by
    ext u
    simp
  refine ⟨s₅, (1 + n) + ((1 + n) + ((1 + n) + (2 + t₅))),
    .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq hex₄ hex₅))),
    by omega, hconst₅, ⟨IsValidPathSystem.empty G A B, harrs₅⟩,
    by simp [hstarts0],
    fun a ha => by
      rw [harr₅ a ha]
      have hne2 : (a : Arr) ≠ a_base + 2 := by omega
      have hne1 : (a : Arr) ≠ a_base + 1 := by omega
      have hne0 : (a : Arr) ≠ a_base := by omega
      simp [s₄, s₃, s₂, s₁, hne2, hne1, hne0],
    fun r hr => by rw [hreg₅ r hr, hreg₄ r hr]⟩

/-! ### Section 2: Outer Augmentation Loop (`mengerLoopRegProg`) -/

/-- Predicate stating that `s.arrs a_vis` is the `0`/`1` visited indicator array of length `2 * n`
for `items : List ℕ`. -/
def IsResVisArr (n : ℕ) (a_vis : Arr) (items : List ℕ) (s : State) : Prop :=
  ∃ (hvis_len : (s.arrs a_vis).length = 2 * n),
    ∀ x : ℕ, (hx : x < 2 * n) →
      (((s.arrs a_vis)[x]'(by rw [hvis_len]; exact hx) ≠ 0 ↔ x ∈ items) ∧
        (s.arrs a_vis)[x]'(by rw [hvis_len]; exact hx) ≤ 1)

theorem IsResVisArr.of_arr_eq {n : ℕ} {a_vis : Arr} {items : List ℕ} {s s' : State}
    (h : IsResVisArr n a_vis items s) (heq : s'.arrs a_vis = s.arrs a_vis) :
    IsResVisArr n a_vis items s' := by
  rcases h with ⟨hlen, hiff⟩
  exact ⟨by rw [heq, hlen], fun x hx => by simp only [heq]; exact hiff x hx⟩

/-- Single round of Menger augmentation inside the `while r_round < k_goal` loop:
1. Allocates `a_q = a_base + 5` of size `2 * n` and seeds residual BFS from `A` (`initSourcesRegProg`).
2. Runs residual BFS (`resBfsLoopRegProg`).
3. Searches for a reached target `b ∈ B` (`findTargetRegProg`).
4. If `r_base + 11 < r_base + 12` (`r_targ < n`), augments the path system (`augmentTraceRegProg`)
   and increments `r_base + 15` (`r_round := r_round + 1`); otherwise sets `r_base + 16 := 0`
   (`r_ok := 0`) and `r_base + 15 := r_base + 14` (`r_round := k_goal`) to exit the loop. -/
def augmentRoundRegBody (a_start a_end a_entries a_A a_B a_base : Arr) (r_base : Reg) : Cmd :=
  .seq (.alloc (a_base + 5) (.reg (r_base + 13)))
    (.seq (initSourcesRegProg a_A a_base r_base)
      (.seq (resBfsLoopRegProg a_start a_end a_entries a_base r_base)
        (.seq (findTargetRegProg a_B a_base r_base)
          (.ite (.op .lt (.reg (r_base + 11)) (.reg (r_base + 12)))
            (.seq (augmentTraceRegProg a_A a_base r_base)
              (.assign (r_base + 15) (.op .add (.reg (r_base + 15)) (.const 1))))
            (.seq (.assign (r_base + 16) (.const 0))
              (.assign (r_base + 15) (.reg (r_base + 14))))))))

/-- Outer loop running at most `k_goal` augmenting rounds. -/
def mengerLoopRegProg (a_start a_end a_entries a_A a_B a_base : Arr) (r_base : Reg) : Cmd :=
  .while (.op .lt (.reg (r_base + 15)) (.reg (r_base + 14)))
    (augmentRoundRegBody a_start a_end a_entries a_A a_B a_base r_base)

theorem mengerLoopRegProg_exec {w n k_goal : ℕ} (G : SimpleGraph (Fin n))
    (lists : Fin n → List ℕ) (A B : Finset (Fin n))
    (a_start a_end a_entries a_A a_B a_base : ℕ) (r_base : ℕ)
    (ha_st : a_start < a_base) (ha_en : a_end < a_base) (ha_ent : a_entries < a_base)
    (ha_A : a_A < a_base) (ha_B : a_B < a_base)
    (hw : 1 < 2 ^ w) (h2n_w : 2 * n < 2 ^ w) (hk_w : k_goal < 2 ^ w)
    (rem round : ℕ) (hrem : round + rem = k_goal)
    {used pred succ : Fin n → ℕ} {s : State}
    (hconst : ConstRegs n k_goal r_base s)
    (hadj : IsAdjList G a_start a_end a_entries lists s)
    (hent_w : (s.arrs a_entries).length < 2 ^ w)
    (hA_bit : IsBitSet A a_A s)
    (hB_bit : IsBitSet B a_B s)
    (hsys : PathSystemState G A B a_base used pred succ s)
    (hcard : (pathStarts used pred).card = round)
    (hr_round : s.regs (r_base + 15) = round)
    (hr_ok : s.regs (r_base + 16) = 1) :
    ∃ s' t,
      Exec w (mengerLoopRegProg a_start a_end a_entries a_A a_B a_base r_base) s s' t ∧
      t ≤ 3 + rem * (65 + 264 * n + 31 * totalAdjEntries lists) ∧
      ConstRegs n k_goal r_base s' ∧
      (∀ a < a_base, s'.arrs a = s.arrs a) ∧
      (∀ r ≥ r_base + 17, s'.regs r = s.regs r) ∧
      ((s'.regs (r_base + 16) = 1 ∧
        ∃ used' pred' succ',
          PathSystemState G A B a_base used' pred' succ' s' ∧
          (pathStarts used' pred').card = k_goal) ∨
       (s'.regs (r_base + 16) = 0 ∧
        ∃ used' pred' succ' items,
          PathSystemState G A B a_base used' pred' succ' s' ∧
          (pathStarts used' pred').card < k_goal ∧
          IsResVisArr n (a_base + 3) items s' ∧
          ResParentInv G A used' pred' succ' (a_base + 4) items s' ∧
          IsResPopClosed G used' pred' succ' items items.length ∧
          (∀ a ∈ A, a.1 ∈ items) ∧
          (∀ b ∈ B, b.1 + n ∉ items))) := by
  have h0_w : 0 < 2 ^ w := by omega
  have hn_w : n < 2 ^ w := by omega
  induction rem generalizing round used pred succ s with
  | zero =>
    have hround_eq : round = k_goal := by omega
    subst hround_eq
    have hcond : (Expr.op .lt (.reg (r_base + 15)) (.reg (r_base + 14))).eval w s = some 0 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr_round, hconst.2.2, hk_w, h0_w]
    exact ⟨s, 3, .while_false hcond, by omega, hconst, fun _ _ => rfl, fun _ _ => rfl,
      Or.inl ⟨hr_ok, used, pred, succ, hsys, hcard⟩⟩
  | succ rem ih =>
    have hround_lt : round < k_goal := by omega
    have hround_w : round < 2 ^ w := by omega
    have hcond : (Expr.op .lt (.reg (r_base + 15)) (.reg (r_base + 14))).eval w s = some 1 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr_round, hconst.2.2,
        hround_w, hk_w, hround_lt, hw]
    -- 0. alloc (a_base + 5) (.reg (r_base + 13))
    let s₀ := s.setArr (a_base + 5) (List.replicate (2 * n) 0)
    have hex₀ : Exec w (.alloc (a_base + 5) (.reg (r_base + 13))) s s₀ (1 + 2 * n) :=
      .alloc (by simp [Expr.eval, checkWord, hconst.2.1, h2n_w])
    have harr₀_lt : ∀ a < a_base + 3, s₀.arrs a = s.arrs a := by
      intro a ha
      have hne5 : (a : Arr) ≠ a_base + 5 := by omega
      simp [s₀, hne5]
    have hconst₀ : ConstRegs n k_goal r_base s₀ := hconst.of_regs_eq rfl rfl rfl
    have hA_bit₀ : IsBitSet A a_A s₀ := hA_bit.of_arr_eq (harr₀_lt a_A (by omega))
    have hsys₀ : PathSystemState G A B a_base used pred succ s₀ :=
      hsys.of_arrs_eq (harr₀_lt a_base (by omega))
        (harr₀_lt (a_base + 1) (by omega)) (harr₀_lt (a_base + 2) (by omega))
    -- 1. initSourcesRegProg
    rcases initSourcesRegProg_exec G A B used pred succ a_A a_base r_base ha_A hw h2n_w
        hconst₀ hA_bit₀ (by simp [s₀]) hsys₀ with
      ⟨s₁, t₁, items₀, hex₁, ht₁, hconst₁, hsys₁, hq₁, hpar₁, hinit₁, harr₁, hreg₁⟩
    have hadj₁ : IsAdjList G a_start a_end a_entries lists s₁ :=
      hadj.of_arrs_eq
        (by rw [harr₁ a_start (by omega), harr₀_lt a_start (by omega)])
        (by rw [harr₁ a_end (by omega), harr₀_lt a_end (by omega)])
        (by rw [harr₁ a_entries (by omega), harr₀_lt a_entries (by omega)])
    have hent₁ : (s₁.arrs a_entries).length < 2 ^ w := by
      rw [harr₁ a_entries (by omega), harr₀_lt a_entries (by omega)]; exact hent_w
    -- 2. resBfsLoopRegProg
    rcases resBfsLoopRegProg_exec G lists A B used pred succ a_start a_end a_entries a_base r_base
        (by omega) (by omega) (by omega) hw h2n_w
        hconst₁ hadj₁ hent₁ hsys₁ hq₁ hpar₁ (IsResPopClosed.zero G used pred succ items₀) hinit₁ with
      ⟨s₂, t₂, items, hex₂, ht₂, hconst₂, _, hsys₂, hq₂, hpar₂, hclosed₂, hinit₂, harr₂, hreg₂⟩
    have hsum_res := sum_resNodeWeight_le_univ lists (Finset.univ \ listFinset (2 * n) (items₀.take 0))
    have hB_bit₂ : IsBitSet B a_B s₂ :=
      hB_bit.of_arr_eq (by rw [harr₂ a_B (by omega), harr₁ a_B (by omega), harr₀_lt a_B (by omega)])
    -- 3. findTargetRegProg
    rcases findTargetRegProg_exec B a_B a_base r_base hw h2n_w hconst₂ hB_bit₂ hq₂ with
      ⟨s₃, t₃, hex₃, ht₃, hconst₃, htarg_le₃, htarg_sound₃, htarg_comp₃, harr₃, hreg₃⟩
    have hsys₃ : PathSystemState G A B a_base used pred succ s₃ :=
      hsys₂.of_arrs_eq (harr₃ a_base) (harr₃ (a_base + 1)) (harr₃ (a_base + 2))
    have hpar₃ : ResParentInv G A used pred succ (a_base + 4) items s₃ :=
      hpar₂.of_arrs_eq (harr₃ (a_base + 4))
    have hvis₃ : IsResVisArr n (a_base + 3) items s₃ :=
      IsResVisArr.of_arr_eq ⟨hq₂.2.2.2.1, hq₂.2.2.2.2.2.1⟩ (harr₃ (a_base + 3))
    have hA_bit₃ : IsBitSet A a_A s₃ :=
      hA_bit.of_arr_eq (by rw [harr₃ a_A, harr₂ a_A (by omega), harr₁ a_A (by omega), harr₀_lt a_A (by omega)])
    have harr₃_lt : ∀ a < a_base, s₃.arrs a = s.arrs a := by
      intro a ha
      rw [harr₃ a, harr₂ a (by omega), harr₁ a (by omega), harr₀_lt a (by omega)]
    have hreg₃_ge : ∀ r ≥ r_base + 12, s₃.regs r = s.regs r := by
      intro r hr
      rw [hreg₃ r (by omega) (by omega), hreg₂ r (by omega), hreg₁ r (by omega)]
      rfl
    -- 4. Branch on r_base + 11 < r_base + 12
    by_cases hlt11 : s₃.regs (r_base + 11) < n
    · -- Target found: augment and continue
      let b₀ : Fin n := ⟨s₃.regs (r_base + 11), hlt11⟩
      have hr_targ : s₃.regs (r_base + 11) = b₀.1 := rfl
      rcases htarg_sound₃ b₀ rfl with ⟨hb₀_B, hb₀_mem⟩
      have hb₀_lt : b₀.1 < n := b₀.2
      have hb₀_w : b₀.1 < 2 ^ w := by omega
      have hcond_ite : (Expr.op .lt (.reg (r_base + 11)) (.reg (r_base + 12))).eval w s₃ = some 1 := by
        simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr_targ, hconst₃.1, hb₀_w, hn_w, hb₀_lt, hw]
      have hlen_le : items.length ≤ 2 * n := hq₂.1.2.1
      rcases augmentTraceRegProg_exec G A B used pred succ a_A a_base r_base ha_A hw h2n_w
          hconst₃ hA_bit₃ hpar₃ hsys₃ hr_targ hb₀_B hb₀_mem hlen_le with
        ⟨s₄, t₄, used', pred', succ', hex₄, ht₄, hconst₄, hsys₄, hcard₄, harr₄, hreg₄⟩
      have hr_round₄ : s₄.regs (r_base + 15) = round := by
        rw [hreg₄ _ (by omega), hreg₃_ge _ (by omega), hr_round]
      have hr_ok₄ : s₄.regs (r_base + 16) = 1 := by
        rw [hreg₄ _ (by omega), hreg₃_ge _ (by omega), hr_ok]
      let s₅ := s₄.setReg (r_base + 15) (round + 1)
      have hex_inc : Exec w (.assign (r_base + 15) (.op .add (.reg (r_base + 15)) (.const 1)))
          s₄ s₅ 4 :=
        .assign (by
          simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr_round₄, hround_w, hw,
            show round + 1 < 2 ^ w by omega])
      have hex_ite : Exec w (.ite (.op .lt (.reg (r_base + 11)) (.reg (r_base + 12)))
          (.seq (augmentTraceRegProg a_A a_base r_base)
            (.assign (r_base + 15) (.op .add (.reg (r_base + 15)) (.const 1))))
          (.seq (.assign (r_base + 16) (.const 0))
            (.assign (r_base + 15) (.reg (r_base + 14))))) s₃ s₅ (3 + (t₄ + 4)) :=
        .ite_true hcond_ite (by omega) (.seq hex₄ hex_inc)
      have hex_body : Exec w (augmentRoundRegBody a_start a_end a_entries a_A a_B a_base r_base)
          s s₅ ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (t₄ + 4)))))) :=
        .seq hex₀ (.seq hex₁ (.seq hex₂ (.seq hex₃ hex_ite)))
      have harr₅_lt : ∀ a < a_base, s₅.arrs a = s.arrs a := by
        intro a ha
        simp [s₅, harr₄ a ha, harr₃_lt a ha]
      have hconst₅ : ConstRegs n k_goal r_base s₅ :=
        hconst₄.of_regs_eq
          (by simp [s₅, State.setReg])
          (by simp [s₅, State.setReg])
          (by simp [s₅, State.setReg])
      have hadj₅ : IsAdjList G a_start a_end a_entries lists s₅ :=
        hadj.of_arrs_eq (harr₅_lt a_start ha_st) (harr₅_lt a_end ha_en) (harr₅_lt a_entries ha_ent)
      have hent₅ : (s₅.arrs a_entries).length < 2 ^ w := by
        rw [harr₅_lt a_entries ha_ent]; exact hent_w
      have hA_bit₅ : IsBitSet A a_A s₅ := hA_bit.of_arr_eq (harr₅_lt a_A ha_A)
      have hB_bit₅ : IsBitSet B a_B s₅ := hB_bit.of_arr_eq (harr₅_lt a_B ha_B)
      have hsys₅ : PathSystemState G A B a_base used' pred' succ' s₅ :=
        ⟨hsys₄.1, hsys₄.2.setReg _ _⟩
      rcases ih (round + 1) (by omega) hconst₅ hadj₅ hent₅ hA_bit₅ hB_bit₅ hsys₅
          (by rw [hcard₄, hcard]) (by simp [s₅])
          (by simp [s₅, State.setReg, hr_ok₄]) with
        ⟨s', t_rem, hex_rem, ht_rem, hconst', harr', hreg', hres'⟩
      have hstep_bound :
          3 + ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (t₄ + 4)))))) ≤
            65 + 264 * n + 31 * totalAdjEntries lists := by
        omega
      have hmul : (rem + 1) * (65 + 264 * n + 31 * totalAdjEntries lists) =
          (65 + 264 * n + 31 * totalAdjEntries lists) +
            rem * (65 + 264 * n + 31 * totalAdjEntries lists) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      refine ⟨s', 3 + ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (t₄ + 4)))))) + t_rem,
        .while_true hcond (by omega) hex_body hex_rem,
        by omega, hconst',
        fun a ha => by rw [harr' a ha, harr₅_lt a ha],
        fun r hr => by
          rw [hreg' r hr]
          simp [s₅, State.setReg, show (r : Reg) ≠ r_base + 15 by omega,
            hreg₄ r (by omega), hreg₃_ge r (by omega)],
        hres'⟩
    · -- No target found: record ok := 0, round := k_goal, and exit immediately
      have hr_targ_n : s₃.regs (r_base + 11) = n := by omega
      have hnoB : ∀ b ∈ B, b.1 + n ∉ items := htarg_comp₃ hr_targ_n
      have hcond_ite : (Expr.op .lt (.reg (r_base + 11)) (.reg (r_base + 12))).eval w s₃ = some 0 := by
        simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr_targ_n, hconst₃.1, hn_w, h0_w]
      let s₄ := s₃.setReg (r_base + 16) 0
      have hex_ok0 : Exec w (.assign (r_base + 16) (.const 0)) s₃ s₄ 2 :=
        .assign (by simp [Expr.eval, checkWord, h0_w])
      let s₅ := s₄.setReg (r_base + 15) k_goal
      have hex_rk : Exec w (.assign (r_base + 15) (.reg (r_base + 14))) s₄ s₅ 2 :=
        .assign (by
          simp [s₄, State.setReg, Expr.eval, checkWord, hconst₃.2.2, hk_w])
      have hex_ite : Exec w (.ite (.op .lt (.reg (r_base + 11)) (.reg (r_base + 12)))
          (.seq (augmentTraceRegProg a_A a_base r_base)
            (.assign (r_base + 15) (.op .add (.reg (r_base + 15)) (.const 1))))
          (.seq (.assign (r_base + 16) (.const 0))
            (.assign (r_base + 15) (.reg (r_base + 14))))) s₃ s₅ (3 + (2 + 2)) :=
        .ite_false hcond_ite (.seq hex_ok0 hex_rk)
      have hex_body : Exec w (augmentRoundRegBody a_start a_end a_entries a_A a_B a_base r_base)
          s s₅ ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (2 + 2)))))) :=
        .seq hex₀ (.seq hex₁ (.seq hex₂ (.seq hex₃ hex_ite)))
      have hconst₅ : ConstRegs n k_goal r_base s₅ :=
        hconst₃.of_regs_eq
          (by simp [s₅, s₄, State.setReg])
          (by simp [s₅, s₄, State.setReg])
          (by simp [s₅, s₄, State.setReg])
      have hr15_₅ : s₅.regs (r_base + 15) = k_goal := by simp [s₅]
      have hcond_end : (Expr.op .lt (.reg (r_base + 15)) (.reg (r_base + 14))).eval w s₅ = some 0 := by
        simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hr15_₅, hconst₅.2.2, hk_w, h0_w]
      have hex_end : Exec w (mengerLoopRegProg a_start a_end a_entries a_A a_B a_base r_base)
          s₅ s₅ 3 := .while_false hcond_end
      have hstep_bound :
          3 + ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (2 + 2)))))) ≤
            65 + 264 * n + 31 * totalAdjEntries lists := by
        omega
      have hmul_ge : 65 + 264 * n + 31 * totalAdjEntries lists ≤
          (rem + 1) * (65 + 264 * n + 31 * totalAdjEntries lists) :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨s₅, 3 + ((1 + 2 * n) + (t₁ + (t₂ + (t₃ + (3 + (2 + 2)))))) + 3,
        .while_true hcond (by omega) hex_body hex_end,
        by omega, hconst₅,
        fun a ha => by simp [s₅, s₄, harr₃_lt a ha],
        fun r hr => by
          simp [s₅, s₄, State.setReg,
            show (r : Reg) ≠ r_base + 15 by omega,
            show (r : Reg) ≠ r_base + 16 by omega,
            hreg₃_ge r (by omega)],
        Or.inr ⟨by simp [s₅, s₄, State.setReg],
          used, pred, succ, items,
          ⟨hsys₃.1, (hsys₃.2.setReg _ _).setReg _ _⟩,
          by omega, hvis₃.of_arr_eq (s' := s₅) rfl, hpar₃.of_arrs_eq (s' := s₅) rfl, hclosed₂,
          hinit₂, hnoB⟩⟩

/-! ### Section 3: Writing Output to `outArr` (`mengerOutputRegProg`) -/

/-! ### Section 4: Pure Decoder and End-to-End `disjointPaths_computesInTime` -/


end GraphMinor.Compute

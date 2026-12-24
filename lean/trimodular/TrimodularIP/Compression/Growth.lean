import TrimodularIP.Compression.Reader
import TrimodularIP.Timing.SmallInteger

/-!
# Width and word bounds when reading signed fields
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



variable {n : ℕ}

def ShortReader (s : Reader n) (k : ℕ) : Prop :=
  s.cursor ≤ k ∧ s.scale.natAbs ≤ 2^k ∧ ∀ i, (s.row i).natAbs ≤ 2^k

theorem small_consume {s : Reader n} {k : ℕ} (h : ShortReader s k) (b : Bool) :
    ShortReader (consume s b) (k+1) := by
  obtain ⟨ha,hb,hc⟩ := h
  have hd : 0 < 2^k := by positivity
  have hw (i) : (s.row i).natAbs ≤ 2^(k+1) := by rw [pow_succ]; have := hc i; omega
  have hz : (s.scale+s.scale).natAbs ≤ 2^(k+1) := by
    rw [pow_succ]; exact (Int.natAbs_add_le _ _).trans (by omega)
  have hu (i) : (charge s.row s.cursor s.scale i).natAbs ≤ 2^(k+1) := by
    unfold charge
    split
    · rw [pow_succ]
      exact (Int.natAbs_add_le _ _).trans (by have := hc i; omega)
    exact hw _
  have h1 : 1 ≤ 2^(k+1) := by rw [pow_succ]; omega
  have h2 := ha.trans (Nat.le_succ k)
  unfold consume
  cases s.phase with
  | none =>
    refine ⟨h2,?_,hw⟩
    cases b <;> exact h1
  | some t =>
    cases t
    · cases b
      · exact ⟨Nat.succ_le_succ ha,Nat.zero_le _,hw⟩
      exact ⟨h2,hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),hw⟩
    cases b
    · exact ⟨h2,hz,hw⟩
    exact ⟨h2,hz,hu⟩

theorem small_read (n : ℕ) (x : Word) :
    ShortReader (x.foldl consume (initial n)) x.length := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨le_rfl,Nat.zero_le _,fun _ ↦ Nat.zero_le _⟩
  | append_singleton x b ih =>
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton] using small_consume ih b

def snapshot (s : Reader n) : Value :=
  .pair (.idx s.cursor) (.pair (.idx (mark s.phase))
    (.pair (.rat s.scale) (.integerVector s.row)))

theorem snapshot_bounds {s : Reader n} {k : ℕ} (h : ShortReader s k) :
    (snapshot s).words ≤ k + (n + n) + 9 ∧ (snapshot s).width ≤ k + 3 := by
  have hmark : mark s.phase ≤ 2 := by
    rcases s.phase with _|(_|_) <;> decide
  constructor
  · simp [snapshot,Value.words,Value.integerVector,Value.rats]
    have := h.1
    omega
  refine max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le
    (Short.Translation.integerSize h.2.1) ?_))
  exact Finset.sup_le fun i _ ↦ Short.Translation.integerSize (h.2.2 i)

end GroupOptimization.TrimodularIP.PriceReduction

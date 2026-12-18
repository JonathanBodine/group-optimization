import GroupOptimization.RAM.Instruction

/-!
# Compiling the static instruction dispatcher

Unroll the finite program at compile time. At runtime each comparison
reduces the counter or selects the next instruction. The exhausted branch
is unreachable on all inputs satisfying the success invariant.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RAMSim OAI.Optimization.LinearProgramming.RAM

variable {Ω : Type*} {E : Env Ω} {U j : Ω → ℕ} {s t : Ω → Registers}

private theorem dispatch (p : Program) (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hb : ∀ u, Bounded (U u) (s u)) (hp : ∀ u, limit p < U u)
    (hj : SP E (fun u ↦ .idx (j u)))
    (he : ∀ u, ∃ i, p[j u]? = some i ∧ execInstr i (s u) = some (t u)) :
    SP E (fun u ↦ .registers (U u) (t u)) := by
  induction p generalizing Ω with
  | nil =>
    refine hs.congr fun u ↦ ?_
    obtain ⟨i, hi, _⟩ := he u
    simp at hi
  | cons i p ih =>
    refine (hj.eq (zero E)).branchOn ?_ ?_
    · intro D l
      refine (hs.pull l).instruction (fun u ↦ hb u.1) i
        (fun u ↦ (le_max_left ..).trans_lt (hp u.1)) ?_
      intro u
      obtain ⟨k, hf, hk⟩ := he u.1
      rw [u.2] at hf
      cases Option.some.inj hf
      exact hk
    · intro D l
      refine ih (hs.pull l) (fun u ↦ hb u.1) (fun u ↦ (le_max_right ..).trans_lt (hp u.1))
        ((hj.pull l).sub (one D)) ?_
      intro u
      obtain ⟨k, hf, hk⟩ := he u.1
      refine ⟨k, ?_, hk⟩
      change p[j u.1 - 1]? = some k
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero u.2
      rw [hq] at hf ⊢
      exact hf

/-- A padded step copies the current registers exactly at and after halting. -/
theorem advanceRAM (p : Program) (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hb : ∀ u, Bounded (U u) (s u)) (hp : ∀ u, limit p < U u)
    (hr : ∀ u, Ready p (s u)) :
    SP E (fun u ↦ .registers (U u) (advance p (s u))) := by
  have ht : SP E (fun u ↦ .bit (decide ((s u).output = none))) :=
    hs.fst.snd.fst.falsity.iff fun _ ↦ by simp
  refine ht.branchOn ?_ ?_
  · intro D l
    refine dispatch p (hs.pull l) (fun u ↦ hb u.1) (fun u ↦ hp u.1)
      (hs.fst.fst.pull l) ?_
    intro u
    obtain ⟨t, he⟩ := hr u.1 u.2
    rw [advance, he]
    exact (fetch he).2
  · intro D l
    exact (hs.pull l).congr fun u ↦ by rw [stopped u.2]

end GroupOptimization.GroupSFM.Machine.Run

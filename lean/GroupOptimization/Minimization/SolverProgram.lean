import GroupOptimization.Minimization.AdvanceProgram

/-!
# A uniform rational full-cube program

There is a single program for all dimensions and submodular oracles. The iteration
counter depends only on n. The common denominator of the weights is an invariant
in the storage proof and is never materialized by the program.
-/

namespace GroupOptimization.GroupSFM

open SchrijverSFM Schrijver Machine

namespace Machine

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {f : ∀ u, ValueFunction (n u)}

theorem Run.powIdx (hn : SP E (fun u ↦ .idx (n u))) (k : ℕ) :
    SP E (fun u ↦ .idx (n u ^ k)) := by
  induction k with
  | zero => simpa using one E
  | succ k ih => exact (ih.mul hn).congr fun _ ↦ by rw [pow_succ]

theorem Run.roundCount (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .idx (rounds (n u))) :=
  (const E 20).mul ((hn.add (.one E)).powIdx 5)

private theorem orbit_storage (hn : Time E.N n) (hr : Time E.N (fun u ↦ rounds (n u)))
    (hg : Growth E R) (hf : ∀ u, Submodular (f u)) :
    Storage E (fun u ↦ rounds (n u)) (fun u j ↦ .pack (orbit (hf u) j))
      (fun u j B ↦ (orbit (hf u) j).Fits (1 + j * increase (n u) (greedySize (R u B)))) := by
  constructor
  · have h := hn.add (.const 1)
    have ho := ((hn.mul hn).add hn).add (.const 1)
    have hs := (h.add h).add (.const 1)
    have ht := ((((h.mul ho).add h).add (.const 1)).add hs).add (.const 1)
    exact (ht.pull Sigma.fst).mono fun _ ↦ Value.pack_words _
  · have hi := growth_increase (Growth.time hn) (growth_greedy hg)
    have h := (Growth.const 1).add ((Growth.time hr).mul hi)
    obtain ⟨d, hd⟩ := (((Growth.const 2).mul h).add (.const 1)).bound
    refine ⟨d, fun i B p ↦ le_trans ?_ (hd i.1 B p.1)⟩
    refine Value.pack_width fun j ↦ ?_
    have hw := p.2.size (orbit_valid (hf i.1) _) j
    exact hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ i.2.isLt.le) 1)) _)

theorem Evaluates.orbit (ev : Evaluates E f R) (hn : SP E (fun u ↦ .idx (n u)))
    (hf : ∀ u, Submodular (f u)) :
    SP E (fun u ↦ .pack (Schrijver.orbit (hf u) (rounds (n u)))) := by
  have hs := orbit_storage hn.idx_time hn.roundCount.idx_time ev.growth hf
  refine (hn.roundCount.loop ?_ hs ?_).forget
  · refine hn.start.weaken fun u _ _ ↦ ?_
    rw [initial, zero_mul, add_zero]
    exact Pack.start_fits _
  · intro D l _ hp hpre
    have ha := (ev.pull l).advance (hn.pull l) hp (fun i ↦ hf i.1)
      (fun i ↦ orbit_valid (hf i.1) i.2.val)
      (L := fun i B ↦ 1 + i.2.val * increase (n i.1) (greedySize (R i.1 B))) hpre
    refine ha.weaken fun i B h ↦ ?_
    rw [successor, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact h

end Machine

/-- Program correctness, including every oracle query, temporary register and
index manipulation, for the rational Schrijver full-cube minimizer. -/
theorem Schrijver.program : CubeProgram solve := by
  intro Ω E n f R hn ev hf
  change ∀ u, Submodular (f u) at hf
  refine (ev.orbit hn hf).share fun D l hp _ ↦ ?_
  have ht := ((ev.pull l).greedyTable hp).forget
  have hx := (hn.pull l).point hp ht
  refine (hp.unreachableSet (fun u ↦ orbit_valid (hf u) _) hx).congr fun u ↦ ?_
  rw [solve, dite_eq_left (hf u)]
  rfl

end GroupOptimization.GroupSFM

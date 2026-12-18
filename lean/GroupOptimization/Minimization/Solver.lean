import GroupOptimization.Minimization.BatchBounds

/-!
# Rational submodular minimization on the full cube

Run the verified Schrijver pivot rule for Vygen's iteration bound, keeping
terminal states fixed. The algorithm queries the given function itself.
Normalization by f(∅) is needed only in the optimality proof.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open SchrijverSFM
open scoped Classical

variable {n : ℕ} {f : ValueFunction n} {P : State n}

/-- At a nonterminal state select the canonical pivot and form the next state. -/
noncomputable def advance (hf : Submodular f) (hv : P.Valid) : State n :=
  if h : Terminal f P.mix then P
  else (P.raw hf (triple (pivot_exists hv h))).compress f

theorem advance_valid (hf : Submodular f) (hv : P.Valid) : (advance hf hv).Valid := by
  rw [advance]
  split
  · exact hv
  · rename_i h
    exact (Pack.raw_correct hf hv (triple_spec (pivot_exists hv h))).1

theorem iteration (hf : Submodular f) (hv : P.Valid) (h : ¬ Terminal f P.mix) :
    Iteration f P.mix (advance hf hv).mix := by
  rw [advance, dite_eq_right h]
  exact (Pack.raw_correct hf hv (triple_spec (pivot_exists hv h))).2

private noncomputable def certified (hf : Submodular f) : ℕ → {Q : State n // Q.Valid}
  | 0 => ⟨Pack.start n, Pack.start_valid n⟩
  | j+1 => ⟨advance hf (certified hf j).2, advance_valid hf (certified hf j).2⟩

noncomputable def orbit (hf : Submodular f) (j : ℕ) := (certified hf j).val

theorem orbit_valid (hf : Submodular f) (j : ℕ) : (orbit hf j).Valid :=
  (certified hf j).property

theorem initial (hf : Submodular f) : orbit hf 0 = Pack.start n := rfl

theorem successor (hf : Submodular f) (j : ℕ) :
    orbit hf (j+1) = advance hf (orbit_valid hf j) := rfl

def rounds (n : ℕ) : ℕ := 20*(n+1)^5

theorem stop (hf : Submodular f) : Terminal f (orbit hf (rounds n)).mix := by
  obtain ⟨k, hk, ht, _⟩ := first_terminal (f := f) (fun j ↦ (orbit hf j).mix)
    (Pack.start_mix n) (fun j ↦ iteration hf (orbit_valid hf j))
  change k ≤ rounds n at hk
  generalize rounds n = r at hk ⊢
  induction r, hk using Nat.le_induction with
  | base => exact ht
  | succ j _ ih =>
    rw [successor, advance, dite_eq_left ih]
    exact ih

/-- A total specification, used only on the submodular inputs on which the
program is required to run. The program does not test submodularity. -/
noncomputable def solve (n : ℕ) : Cube (Fin n) ℚ := fun f ↦
  if hf : Submodular f then unreachable f (orbit hf (rounds n)).mix else ∅

private theorem normalized_point (f : ValueFunction n) (w : Mixture n) :
    point (SchrijverSFM.normalize f) w = point f w := by
  have he : greedy (SchrijverSFM.normalize f) = greedy f := by
    funext o v
    simp [greedy, SchrijverSFM.normalize]
  funext v
  simp only [point, he]

private theorem normalized_unreachable (f : ValueFunction n) (w : Mixture n) :
    unreachable (SchrijverSFM.normalize f) w = unreachable f w := by
  ext v
  rw [unreachable, unreachable, Finset.mem_filter, Finset.mem_filter]
  simp only [distance, normalized_point]

theorem correct (n) : SolvesCube (solve n) := by
  intro f hf Y
  change Submodular f at hf
  let w := (orbit hf (rounds n)).mix
  have hs : Submodular (SchrijverSFM.normalize f) := by
    intro X Z
    unfold SchrijverSFM.normalize
    linarith [hf X Z]
  have ht : Terminal (SchrijverSFM.normalize f) w := by
    simp only [Terminal, normalized_point, normalized_unreachable]
    exact stop hf
  have h := (terminalOptimality n (SchrijverSFM.normalize f) w hs (by simp [SchrijverSFM.normalize])
    (orbit_valid hf _).convex ht).2.2 Y
  rw [normalized_unreachable] at h
  rw [solve, dite_eq_left hf]
  exact (sub_le_sub_iff_right _).mp h

end GroupOptimization.GroupSFM.Schrijver

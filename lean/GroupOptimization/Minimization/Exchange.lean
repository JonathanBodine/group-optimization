import GroupOptimization.Minimization.BackSubstitution

/-!
# Deterministic triangular exchanges

The old exchange existence proof in SchrijverSFM leaves two representation issues open.
We specify the order even in unused columns and the coefficient even outside
the interval. A zero diagonal selects the last eligible vertex by index.
With positive diagonals the reverse-rank system characterizes all the coefficients.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine SchrijverSFM
open scoped Classical Matrix
open private exists_move moved_column sum_greedy interval_mem triangular_solve lifted_rows
  from GroupOptimization.Algorithms.SubmodularMin

variable {n : ℕ} {o : Order n} {s t : Fin n} {f : ValueFunction n}

noncomputable def move (o : Order n) (s v : Fin n) : Order n :=
  if h : o s < o v then (exists_move o h).choose else o

theorem moved {v : Fin n} (h : o s < o v) : MovedBefore o (move o s v) s v := by
  rw [move, dite_eq_left h]
  exact (exists_move o h).choose_spec

noncomputable def changes (f : ValueFunction n) (o : Order n) (s : Fin n) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun v u ↦ greedy f (move o s v) u - greedy f o u

theorem signs (hs : Submodular f) (v : Fin n) (hv : v ∈ interval o s t) :
    MovedBefore o (move o s v) s v ∧ 0 ≤ changes f o s v v ∧
    (∀ u, u ≠ v → changes f o s v u ≤ 0) ∧
    ∀ u, o u < o s ∨ o v < o u → changes f o s v u = 0 := by
  have h := (interval_mem.mp hv).1
  exact ⟨moved h, moved_column hs h (moved h)⟩

theorem changes_sum (f : ValueFunction n) (o : Order n) (s v : Fin n) :
    ∑ u, changes f o s v u = 0 := by
  simp [changes, Finset.sum_sub_distrib, sum_greedy]

def Vanishes (f : ValueFunction n) (o : Order n) (s t : Fin n) : Prop :=
  ∃ v ∈ interval o s t, changes f o s v v = 0

theorem changes_pos (hs : Submodular f) (h : ¬ Vanishes f o s t)
    (v) (hv : v ∈ interval o s t) : 0 < changes f o s v v :=
  (signs hs v hv).2.1.lt_of_ne fun e ↦ h ⟨v, hv, e.symm⟩

/-- Proof-only specification of the reverse-rank solve. -/
theorem exists_coefficients (hs : Submodular f) (h : ¬ Vanishes f o s t) :
    ∃ x, Backwards o (interval o s t) t (changes f o s) x ∧ ∀ u, 0 ≤ x u := by
  obtain ⟨y, hy⟩ := triangular_solve o t (changes f o s) _ (changes_pos hs h)
    fun v hv ↦ (signs hs v hv).2.2.1
  let x := fun v ↦ if v ∈ interval o s t then y v else 0
  have hx (v) (hv : v ∈ interval o s t) : x v = y v := ite_eq_left hv
  refine ⟨x, ⟨fun v hv ↦ (changes_pos hs h v hv).ne', fun v hv ↦ ite_eq_right hv, ?_⟩, ?_⟩
  · intro v hv
    rw [hx v hv, ← (hy v hv).2]
    congr 1
    exact Finset.sum_congr rfl fun w hw ↦ by rw [hx w (Finset.mem_filter.mp hw).1]
  · intro v
    dsimp [x]
    split
    · rename_i hv; exact (hy v hv).1
    · exact le_rfl

noncomputable def coefficients (hs : Submodular f) (h : ¬ Vanishes f o s t) :=
  (exists_coefficients hs h).choose

theorem coefficients_system (hs : Submodular f) (h : ¬ Vanishes f o s t) :
    Backwards o (interval o s t) t (changes f o s) (coefficients hs h) :=
  (exists_coefficients hs h).choose_spec.1

theorem coefficients_nonneg (hs : Submodular f) (h : ¬ Vanishes f o s t) :
    ∀ u, 0 ≤ coefficients hs h u :=
  (exists_coefficients hs h).choose_spec.2

theorem coefficients_pos (hs : Submodular f) (hst : o s < o t) (h : ¬ Vanishes f o s t) :
    0 < ∑ w, coefficients hs h w := by
  have ht := interval_mem.mpr ⟨hst, le_rfl⟩
  have hf : (interval o s t).filter (fun w ↦ o t < o w) = ∅ :=
    Finset.filter_false_of_mem fun _ hw ↦ not_lt_of_ge (interval_mem.mp hw).2
  have he := (coefficients_system hs h).eqn t ht
  rw [hf, Finset.sum_empty, add_zero, ite_eq_left rfl] at he
  have hp : 0 < coefficients hs h t :=
    pos_of_mul_pos_left (he ▸ show 0 < (1 : ℚ) from one_pos) (changes_pos hs h t ht).le
  exact Finset.sum_pos' (fun w _ ↦ coefficients_nonneg hs h w) ⟨t, Finset.mem_univ t, hp⟩

noncomputable def exchange (hs : Submodular f) (o : Order n) (s t : Fin n) : Exchange n :=
  if h : Vanishes f o s t then
    ⟨move o s, fun w ↦ if w = pick h then 1 else 0, 0⟩
  else
    let x := coefficients hs h
    let δ := (∑ w, x w)⁻¹
    ⟨move o s, fun w ↦ δ * x w, δ⟩

@[simp] theorem exchange_moved (hs : Submodular f) (o : Order n) (s t : Fin n) :
    (exchange hs o s t).moved = move o s := by
  unfold exchange
  split <;> rfl

theorem triangular (hs : Submodular f) (hst : o s < o t) :
    Triangular f o s t (exchange hs o s t) := by
  let I := interval o s t
  let C := changes f o s
  rw [exchange]
  split
  · rename_i h
    have hv := (pick_spec h).1
    have hn (u) : C (pick h) u ≤ 0 := by
      by_cases he : u = pick h
      · rw [he]; exact (pick_spec h).2.le
      · exact (signs hs _ hv).2.2.1 u he
    have hall (u) : C (pick h) u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun u _ ↦ hn u)).mp
        (changes_sum ..) u (Finset.mem_univ _)
    refine ⟨signs hs, Or.inl ⟨rfl, _, hv, hall, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
    · intro w _; dsimp; split <;> norm_num
    · change (∑ w ∈ interval o s t, if w = pick h then (1 : ℚ) else 0) = 1
      simp [hv]
    · intro u
      change (∑ w ∈ I, (if w = pick h then 1 else 0) * C w u) = 0 * _
      simp [ite_mul, hall]
  · rename_i h
    let x := coefficients hs h
    let δ := (∑ w, x w)⁻¹
    have hp := coefficients_pos hs hst h
    have hd : 0 < δ := inv_pos.mpr hp
    have he : δ * (∑ w ∈ I, x w) = 1 := by
      have hu : ∑ w ∈ I, x w = ∑ w, x w :=
        Finset.sum_subset (Finset.subset_univ _) fun w _ ↦ (coefficients_system hs h).outside w
      rw [hu]
      exact inv_mul_cancel₀ hp.ne'
    refine ⟨signs hs, Or.inr ⟨hd, x, fun v hv ↦ ⟨changes_pos hs h _ hv,
      coefficients_nonneg hs h v, rfl, (coefficients_system hs h).eqn _ hv⟩, he⟩,
      fun v _ ↦ mul_nonneg hd.le (coefficients_nonneg hs h v), (Finset.mul_sum ..).symm.trans he,
      ?_⟩
    intro u
    change (∑ v ∈ I, δ * x v * C v u) = δ * direction s t u
    simp only [mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (lifted_rows hst C x (fun w _ ↦ changes_sum ..)
      (fun w hw ↦ (signs hs w hw).2.2.2) (coefficients_system hs h).eqn u)

end GroupOptimization.GroupSFM.Schrijver

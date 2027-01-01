import GeneralDeltaChallenges.Paper2TUPivots

/-! # Explicit resource bounds for pivot closure -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch

variable {r n : ℕ}

@[simp] theorem mem_letters (a : Bool × Pivot r n) : a ∈ letters r n := by
  rcases a with ⟨b,i,j⟩
  cases b <;> simp [letters]

theorem letters_length : (letters r n).length = 2*r*n := by
  have eq {A B : Type} (a : List A) (b : List B) :
      (a.product b).length = a.length * b.length := List.length_product ..
  simp [letters,eq]
  ring

theorem mem_plans {p : Plan r n} {t : ℕ} : p ∈ plans r n t ↔ p.length ≤ t := by
  induction t generalizing p with
  | zero => simp [plans]
  | succ t ih =>
    cases p with
    | nil => simp [plans]
    | cons a p => simp [plans,ih]

private theorem sum_bound {α : Type} (xs : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  have le := List.sum_le_length_nsmul (xs.map f) c (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x hx)
  simpa using le

theorem plan_count (r n t : ℕ) : (plans r n t).length ≤ (1+2*r*n)^t := by
  induction t with
  | zero => simp [plans]
  | succ t ih =>
    rw [plans,List.length_cons,List.length_flatMap,pow_succ]
    have h := sum_bound (letters r n) (fun a ↦ ((plans r n t).map (a :: ·)).length)
      ((1+2*r*n)^t) (fun _ _ ↦ by simpa)
    rw [letters_length] at h
    have pos : 0 < (1+2*r*n)^t := by positivity
    nlinarith

theorem side_lengths (p : Plan r n) :
    (side p true).length + (side p false).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨b,i,j⟩
    cases b <;> simp [side] at ih ⊢ <;> omega

variable {K : Type} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem update_work (P : Chart K r n) (a : Pivot r n) : (update P a).work ≤ 3*r*n := by
  simp only [update,Counted.dense]
  refine le_trans (b := ∑ _ : Fin r, ∑ _ : Fin n, (3 : ℕ)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split <;> simp [Counted.read,Counted.div,Counted.mul,Counted.sub]
  · simp
    exact le_of_eq (by ring)

theorem run_work (P : Chart K r n) (p : List (Pivot r n)) :
    (run P p).work ≤ (1+3*r*n)*p.length := by
  induction p generalizing P with
  | nil => simp [run]
  | cons a p ih =>
    have ht := ih (update P a).val
    have hu := update_work P a
    rw [run,List.length_cons,Nat.mul_succ]
    split <;> simp only [Counted.nz] <;> omega

theorem support_work (P : Chart K r n) : (support P).work = r*n := by
  simp [support,Counted.dense,Counted.nz]

theorem trial_work (P : Chart K r n) (S : Family n) (p : Plan r n) :
    (trial P S p).work ≤ (1+3*r*n)*p.length + 2*r*n := by
  have h := Nat.add_le_add (run_work P (side p true)) (run_work P (side p false))
  rw [← Nat.mul_add,side_lengths] at h
  unfold trial
  dsimp only
  split <;> simp only [support_work] <;> nlinarith

theorem budget (P : Chart K r n) (S : Family n) (t : ℕ) :
    (reduce P S t).val.length ≤ (1+2*r*n)^t ∧
    (reduce P S t).work ≤ (1+2*r*n)^t * ((1+3*r*n)*t + 2*r*n) := by
  have count := plan_count r n t
  let jobs := (plans r n t).map (trial P S)
  have size : jobs.length ≤ (1+2*r*n)^t := by simpa [jobs]
  constructor
  · exact (List.length_filterMap_le ..).trans size
  refine (sum_bound jobs Counted.work _ ?_).trans (Nat.mul_le_mul_right _ size)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact (trial_work P S p).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (mem_plans.mp hp)) _)

theorem polynomial (P : Chart K r n) (S : Family n) (t : ℕ) (small : r ≤ n)
    (pos : 1 ≤ n) : (reduce P S t).work ≤ 3^t * (4*t+2) * n^(2*t+4) := by
  have base : 1+2*r*n ≤ 3*n^2 := by nlinarith
  have one : 1+3*r*n ≤ 4*n^2 := by nlinarith
  have two : 2*r*n ≤ 2*n^2 := by nlinarith
  calc
    _ ≤ _ := (budget P S t).2
    _ ≤ (3*n^2)^t * (4*n^2*t + 2*n^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left base _)
        (Nat.add_le_add (Nat.mul_le_mul_right _ one) two)
    _ = 3^t * (4*t+2) * n^(2*t+2) := by rw [mul_pow,← pow_mul,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))

end GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch

import GroupOptimization.Graphic.Pool

/-!
# Label convolution with witness recovery

Retain a minimum-cost partial assignment for each attainable
prefix sum. The computation stores actual row indices and recomputes
the price of a proposed extension from the original entries.
-/

namespace GroupOptimization.Graphic.Pool

open Plan

variable {G : Type*} [AddCommGroup G] {k r : ℕ} {M : Pool G k r}
  {t : ℕ} {j : Fin k} {i : Fin r} {X : Plan k r} {g : G} {D : Records G k r}

theorem Best.some_iff {o : Option (Plan k r)} (h : M.Best t g o) :
    o.isSome ↔ ∃ X, M.feasible t g X := by
  cases o with
  | none => exact ⟨by simp,by rintro ⟨Y,hy⟩; exact (h _ hy).elim⟩
  | some X => exact ⟨fun _ ↦ ⟨X,h.1⟩,fun _ ↦ rfl⟩

theorem Best.plan {o : Option (Plan k r)} (h : M.Best t g o) (he : o.isSome) :
    M.feasible t g (o.getD blank) ∧
      ∀ Y, M.feasible t g Y → Plan.sum M.price (o.getD blank) ≤ Plan.sum M.price Y := by
  cases o with
  | none => contradiction
  | some _ => exact h

theorem proposal_feasible (hd : ∀ a, M.Best j.val a (D a)) (hi : M.eligible D j g i) :
    M.feasible (j.val+1) g (M.proposal D j g i) := by
  have h := ((hd _).plan hi.2).1
  refine ⟨h.1.put hi.1,?_⟩
  rw [proposal,sum_put _ _ _ _ (h.1.later j le_rfl),h.2,sub_add_cancel]

theorem exists_proposal (hd : ∀ a, M.Best j.val a (D a)) (hx : M.feasible (j.val+1) g X) :
    ∃ i, M.eligible D j g i ∧ Plan.sum M.price (M.proposal D j g i) ≤ Plan.sum M.price X := by
  obtain ⟨i,hi,ha⟩ := hx.1.used j (Nat.lt_succ_self _)
  have he : M.feasible j.val (g - M.label j i) (Plan.erase X j) := by
    refine ⟨hx.1.erase,eq_sub_iff_add_eq.mpr ?_⟩
    rw [← sum_put _ _ _ _ (erase_here _ _),put_erase hi,hx.2]
  have hh := hd (g - M.label j i)
  have hm := hh.some_iff.mpr ⟨_,he⟩
  obtain ⟨hv,hb⟩ := hh.plan hm
  refine ⟨i,⟨ha,hm⟩,?_⟩
  rw [proposal,sum_put _ _ _ _ (hv.1.later j le_rfl)]
  have hh' := add_le_add_left (hb _ he) (M.price j i)
  rwa [← sum_put _ _ _ _ (erase_here _ _),put_erase hi] at hh'

theorem step_best (hd : ∀ a, M.Best j.val a (D a)) (g : G) :
    M.Best (j.val+1) g (M.step D j g) := by
  unfold step
  cases hc : M.chosen D j g with
  | none =>
    intro X hx
    obtain ⟨i,hi,_⟩ := exists_proposal hd hx
    exact cheapest_none hc i hi
  | some i =>
    obtain ⟨hi,hle⟩ := cheapest_some hc
    refine ⟨proposal_feasible hd hi,fun Y hy ↦ ?_⟩
    obtain ⟨a,ha,hb⟩ := exists_proposal hd hy
    exact (hle a ha).trans hb

variable [DecidableEq G] (M)

theorem zero_best (g : G) : M.Best 0 g (M.records 0 g) := by
  simp only [records]
  split
  · subst g
    refine ⟨⟨⟨fun j hj ↦ (Nat.not_lt_zero j.val hj).elim,fun _ _ ↦ rfl⟩,?_⟩,?_⟩
    · simp [Plan.sum,Plan.blank]
    · intro X hx
      rw [hx.1.zero]
  · rename_i hn
    intro X hx
    have h := hx.2
    simp [hx.1.zero,Plan.sum,Plan.blank] at h
    exact hn h.symm

theorem records_best (t : ℕ) (ht : t ≤ k) (g : G) : M.Best t g (M.records t g) := by
  induction t generalizing g with
  | zero => exact M.zero_best g
  | succ t ih =>
    rw [records,dite_eq_left (show t < k from ht)]
    exact step_best (j := ⟨t,ht⟩) (ih (Nat.le_of_succ_le ht)) g

end GroupOptimization.Graphic.Pool

import GeneralDeltaChallenges.PruneGrid

/-! # Collapsing the gaps between sampled grid coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Function Relations

variable {m n : ℕ}

/-- Consecutive equalities propagate along any closed interval. -/
private theorem interval (u : Bits (Fin (n+1))) (a b : Fin (n+1)) (le : a ≤ b)
    (step : ∀ j : Fin n, a ≤ j.castSucc → j.succ ≤ b → u j.castSucc = u j.succ) :
    u a = u b := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm le (Fin.zero_le _)]
  | succ j ih =>
    rcases le.eq_or_lt with eq | lt
    · rw [eq]
    have h : a ≤ j.castSucc := Nat.le_of_lt_succ lt
    exact (ih h (fun k hk kj ↦ step k hk (kj.trans Fin.castSucc_lt_succ.le))).trans
      (step j h le_rfl)

theorem makeAxis : MakeAxis := by
  intro n m r
  have rise (i : Fin m) : r i.castSucc < r i.succ := r.strictMono Fin.castSucc_lt_succ
  let a (i : Fin m) : Fin n :=
    ⟨(r i.castSucc).val,Nat.lt_of_lt_of_le (rise i) (Nat.le_of_lt_succ (r i.succ).isLt)⟩
  have left (i) : (a i).castSucc = r i.castSucc := rfl
  have gap (i) : (a i).succ ≤ r i.succ := rise i
  -- Round up to the next sampled coordinate, saturating at the last one.
  let T (j : Fin (n+1)) := univ.filter fun k ↦ j ≤ r k ∨ k = Fin.last m
  have ne (j) : (T j).Nonempty :=
    ⟨Fin.last m,mem_filter.mpr ⟨mem_univ _,.inr rfl⟩⟩
  let p (j) := (T j).min' (ne j)
  have spec (j) : j ≤ r (p j) ∨ p j = Fin.last m :=
    (mem_filter.mp (min'_mem (T j) (ne j))).2
  have least (j k) (h : j ≤ r k) : p j ≤ k :=
    min'_le _ _ (mem_filter.mpr ⟨mem_univ _,.inl h⟩)
  have mono : Monotone p := by
    intro j k le
    rcases spec k with h|h
    · exact least _ _ (le.trans h)
    rw [h]
    exact Fin.le_last _
  have back (i) : p (r i) = i := by
    apply le_antisymm (least _ _ le_rfl)
    rcases spec (r i) with h|h
    · exact r.le_iff_le.mp h
    rw [h]
    exact Fin.le_last _
  have right (i) : p (a i).succ = i.succ := by
    apply le_antisymm (least _ _ (gap i))
    rcases spec (a i).succ with h|h
    · have lt : r i.castSucc < r (p (a i).succ) := h
      exact r.lt_iff_lt.mp lt
    rw [h]
    exact Fin.le_last _
  refine ⟨a,p,?_,back,fun i ↦ back i.castSucc,right,?_,?_⟩
  · intro i j eq
    have h : r i.castSucc = r j.castSucc := congrArg Fin.castSucc eq
    exact Fin.castSucc_injective _ (r.injective h)
  · intro j out
    apply le_antisymm (mono Fin.castSucc_lt_succ.le)
    rcases spec j.castSucc with h|h
    · rcases h.eq_or_lt with eq|lt
      · generalize p j.castSucc = k at eq ⊢
        cases k using Fin.lastCases with
        | last => exact Fin.le_last _
        | cast k => exact (out ⟨k,Fin.castSucc_injective _ ((left k).trans eq.symm)⟩).elim
      exact least _ _ (show j.succ ≤ r (p j.castSucc) from lt)
    rw [h]
    exact Fin.le_last _
  intro u flat i
  refine ⟨rfl,interval u _ _ (gap i) ?_⟩
  intro j lo hi
  apply flat j
  rintro ⟨k,rfl⟩
  have l := mono lo
  have h := mono hi
  rw [right,left,back] at l
  rw [right,back] at h
  exact Fin.castSucc_lt_succ.not_ge (h.trans l)

end GroupOptimization.GeneralDeltaIP.Prune

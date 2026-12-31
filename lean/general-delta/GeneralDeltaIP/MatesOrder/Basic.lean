import GeneralDeltaChallenges.MatesOrder

namespace GroupOptimization.GeneralDeltaIP.Mates

open Function

theorem noBacktrack : NoBacktrack := by
  intro n v inj a b
  induction b using Fin.induction with
  | zero => exact fun lt ↦ (Fin.zero_le a).not_gt lt |>.elim
  | succ j ih =>
    intro lt adj
    have le : a ≤ j.castSucc := Nat.le_of_lt_succ lt
    have step := adj j le le_rfl
    have cases' (i : Fin n) (hi : i.succ ≤ j.succ) : i.succ ≤ j.castSucc ∨ i = j := by
      rcases (Fin.succ_le_succ_iff.mp hi).lt_or_eq with h | h
      · exact .inl h
      · exact .inr h
    rcases le.eq_or_lt with rfl | strict
    · have only (i : Fin n) (lo : j.castSucc ≤ i.castSucc) (hi : i.succ ≤ j.succ) : i = j :=
        le_antisymm (Fin.succ_le_succ_iff.mp hi) (Fin.castSucc_le_castSucc_iff.mp lo)
      rcases step with up | down
      · left
        refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega, ?_⟩
        intro i lo hi
        rw [only i lo hi]
        omega
      · right
        refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega, ?_⟩
        intro i lo hi
        rw [only i lo hi]
        omega
    have prev := ih strict (fun i lo hi ↦ adj i lo (hi.trans Fin.castSucc_lt_succ.le))
    have sj : a.val < j.val := strict
    let l : Fin n := ⟨j.val-1, by omega⟩
    have pred : l.succ = j.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, l]; omega)
    have lo : a ≤ l.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, l]; omega
    have hi : l.succ ≤ j.castSucc := pred.le
    have diff : v l.castSucc ≠ v j.succ :=
      inj.ne (lt_trans Fin.castSucc_lt_succ (pred.trans_lt Fin.castSucc_lt_succ)).ne
    have before := adj l lo (hi.trans Fin.castSucc_lt_succ.le)
    rw [pred] at before
    rcases prev with ⟨eq, inc⟩ | ⟨eq, dec⟩
    · have pos := inc l lo hi
      rw [pred] at pos
      have up : v j.castSucc + 1 = v j.succ := by omega
      left
      refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at eq ⊢; omega, ?_⟩
      intro i li ri
      rcases cases' i ri with old | rfl
      · exact inc i li old
      · omega
    · have neg := dec l lo hi
      rw [pred] at neg
      have down : v j.succ + 1 = v j.castSucc := by omega
      right
      refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at eq ⊢; omega, ?_⟩
      intro i li ri
      rcases cases' i ri with old | rfl
      · exact dec i li old
      · omega

private theorem head_iff {n : ℕ} (M : Matching n) (s : Bool) (i : Fin n) :
    heading M (i.castSucc, s) = true ↔
      index (M.mate (i.castSucc, s)) < index (M.mate (i.succ, s)) := by
  rw [heading, decide_eq_true_eq]
  constructor
  · rintro ⟨j, eq, lt⟩
    obtain rfl := Fin.castSucc_injective _ eq
    exact lt
  · exact fun lt ↦ ⟨i, rfl, lt⟩

private theorem interval (coords : Coordinates) {n : ℕ} (M : Matching n) (s : Bool)
    (a b : Fin (n+1)) (lt : a < b) (run : follows M (a,s) (b,s)) :
    index (M.mate (b,s)) + a.val ≤ index (M.mate (a,s)) + b.val ∧
    ∀ i, a ≤ i → i < b → (heading M (i,s) = true ↔
      index (M.mate (a,s)) < index (M.mate (b,s))) := by
  let v (i : Fin (n+1)) := index (M.mate (i,s))
  have inj : Injective v := fun _ _ eq ↦
    congrArg Prod.fst (M.twice.injective (coords.1 eq))
  have adj (i : Fin n) (lo : a ≤ i.castSucc) (hi : i.succ ≤ b) :=
    coords.2.2.2 _ _ (run.2.2 i lo hi)
  have dir := noBacktrack v inj a b lt adj
  change v b + a.val ≤ v a + b.val ∧ ∀ i, a ≤ i → i < b →
    (heading M (i,s) = true ↔ v a < v b)
  constructor
  · rcases dir with ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega
  intro i lo hi
  let j : Fin n := ⟨i.val, by omega⟩
  have next : j.succ ≤ b := hi
  rw [show i = j.castSucc from rfl, head_iff]
  change v j.castSucc < v j.succ ↔ v a < v b
  rcases dir with ⟨eq, inc⟩ | ⟨eq, dec⟩
  · exact iff_of_true (inc j lo next) (by omega)
  · exact iff_of_false (dec j lo next).not_gt (by omega)

theorem followsOrder_of_index (coords : Coordinates) : Follows := by
  rintro n M ⟨a, s⟩ ⟨b, t⟩ run
  have same : s = t := run.1
  subst t
  rcases (show a ≤ b from run.2.1).eq_or_lt with rfl | lt
  · exact ⟨id, fun bad ↦ (lt_irrefl _ bad).elim, fun _ _ _ ↦ rfl⟩
  obtain ⟨bound, head⟩ := interval coords M s a b lt run
  refine ⟨?_, ?_, ?_⟩
  · unfold primary
    have shift : index (a,s) + b.val = index (b,s) + a.val := by
      cases s <;> simp [index] <;> omega
    omega
  · intro _
    have ne : index (M.mate (a,s)) ≠ index (M.mate (b,s)) := fun eq ↦
      lt.ne (congrArg Prod.fst (M.twice.injective (coords.1 eq)))
    unfold oriented
    split
    · exact (head a le_rfl lt).mp (by assumption)
    · exact lt_of_le_of_ne (le_of_not_gt (mt (head a le_rfl lt).mpr (by assumption))) ne.symm
  · rintro ⟨c, t⟩ tail later
    have st : s = t := tail.1
    subst t
    have bc : b < c := (coords.2.2.1 b c s).mp later
    have full : follows M (a,s) (c,s) := by
      refine ⟨rfl, (lt.trans bc).le, ?_⟩
      intro i lo hi
      rcases le_or_gt b i.castSucc with le | gt
      · exact tail.2.2 i le hi
      · exact run.2.2 i lo gt
    have all := (interval coords M s a c (lt.trans bc) full).2
    exact Bool.eq_iff_iff.mpr ((all b lt.le bc).trans (all a le_rfl (lt.trans bc)).symm)

end GroupOptimization.GeneralDeltaIP.Mates

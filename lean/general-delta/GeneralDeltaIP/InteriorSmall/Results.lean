import GeneralDeltaChallenges.InteriorStars

/-! # A potential with differences supported on one interior star

Every other vertex reaches the origin along a row and column missing
the center. Hence all edges at the center have the same binary difference.
-/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Grid Relations

variable {n : ℕ} {v : Vertex n} {u : Bits (Vertex n)}

private theorem away (hv : deep v) (zero : ∀ e, ¬ hits v e → difference n u e = 0)
    (w : Vertex n) (ne : w ≠ v) : u w = u (0,0) := by
  have row (i j : Fin (n+1)) (hi : i ≠ v.1) : u (i,j) = u (i,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have off : ¬ hits v (.inr (i,k)) := by
        rintro (eq|eq) <;> exact hi (congrArg Prod.fst eq)
      exact (sub_eq_zero.mp (zero _ off)).symm.trans ih
  have col (i j : Fin (n+1)) (hj : j ≠ v.2) : u (i,j) = u (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have off : ¬ hits v (.inl (k,j)) := by
        rintro (eq|eq) <;> exact hj (congrArg Prod.snd eq)
      exact (sub_eq_zero.mp (zero _ off)).symm.trans ih
  obtain ⟨a,_,b,_⟩ := hv
  have nz (t : Fin (n+1)) (ht : 2 ≤ t.val) : 0 ≠ t := by
    rintro rfl
    simp at ht
  by_cases h : w.1 = v.1
  · exact (col _ _ (fun e ↦ ne (Prod.ext h e))).trans (row _ _ (nz _ a))
  exact (row _ _ h).trans (col _ _ (nz _ b))

private theorem distinct (e : Edge n) : left e ≠ right e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · intro eq
    have : i.val = i.val + 1 := congrArg (fun w : Vertex n ↦ w.1.val) eq
    omega
  intro eq
  have : j.val = j.val + 1 := congrArg (fun w : Vertex n ↦ w.2.val) eq
  omega

theorem starSmall : StarSmall := by
  rintro n v hv _ ⟨u,rfl⟩ zero e f he hf
  have read (i : Edge n) (hi : hits v i) : difference n u i = u v - u (0,0) := by
    have eq : difference n u i = u (left i) - u (right i) := by cases i <;> rfl
    rw [eq]
    rcases hi with h|h
    · rw [h,away hv zero _ (fun r ↦ distinct i (h.trans r.symm))]
    rw [h,away hv zero _ (fun l ↦ distinct i (l.trans h.symm))]
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  exact (read e he).trans (read f hf).symm

end GroupOptimization.GeneralDeltaIP.Interior

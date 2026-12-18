import GroupOptimization.LP.Padding

/-!
# Register programs for prepending and removing slots

The first proof generalizes the rational consQ routine to arbitrary
entries, including entire rows. No lookup uses an empty vector.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}

theorem prepend {a : Ω → Value} {x : ∀ u, Fin (n u) → Value}
    (hx : SP E (fun u ↦ .vec (n u) (x u))) (ha : SP E a) :
    SP E (fun u ↦ .vec (n u + 1) (Fin.cons (a u) (x u))) := by
  refine (hx.len.add (.one E)).vec fun D l hi ↦ ?_
  have h0 := hi.eq (zero D)
  refine h0.branchOn ?_ ?_
  · intro F r
    exact (ha.pull (r.trans l)).congr fun i ↦ by
      rw [show i.1.2 = 0 from Fin.ext i.2, Fin.cons_zero]
  · intro F r
    let j := fun i : {i : Steps fun u ↦ n u + 1 // ¬ i.2.val = 0} ↦
      (⟨i.1.2.val - 1, by
        have : i.1.2.val < n i.1.1 + 1 := i.1.2.isLt
        have := i.2
        omega⟩ : Fin (n i.1.1))
    have hj := (hi.pull r).sub (.one F)
    refine ((hx.pull (r.trans l)).get (i := j) hj).congr fun i ↦ ?_
    have h : (j i).succ = i.1.2 := by
      apply Fin.ext
      have := i.2
      simp only [Fin.val_succ, j]
      omega
    rw [← h, Fin.cons_succ]

theorem padQ {x : ∀ u, Fin (n u) → ℚ} (h : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (LP.pad (x u))) := by
  refine (h.prepend (.zeroQ E)).congr fun u ↦ ?_
  apply congrArg (Value.vec (n u + 1))
  funext i
  cases i using Fin.cases <;> simp [LP.pad]

theorem tailQ {x : ∀ u, Fin (n u+1) → ℚ} (h : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (Fin.tail (x u))) := by
  have hn : SP E (fun u ↦ .idx (n u)) := (h.len.sub (.one E)).congr fun _ ↦ by simp
  exact hn.vector fun D l hi ↦
    (h.pull l).entry (j := fun i : Steps n ↦ i.2.succ) (hi.add (.one D))

theorem iteRats {x y : ∀ u, Fin (n u) → ℚ} {P : Ω → Prop} [DecidablePred P]
    (h : SP E (fun u ↦ .bit (decide (P u))))
    (hx : SP E (fun u ↦ .rats (x u))) (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .rats (if P u then x u else y u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl

theorem borderQ {m : Ω → ℕ} {A : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℚ}
    (h : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (LP.border (A u))) := by
  have first : SP E (fun u ↦ .rats (0 : Fin (n u + 1) → ℚ)) :=
    (hn.add (.one E)).vector fun D _ _ ↦ .zeroQ D
  have rest : SP E (fun u ↦ .vec (m u) fun i ↦ .rats (LP.pad (A u i))) :=
    h.len.vec fun _ l hi ↦ ((h.pull l).line hi).padQ
  refine (rest.prepend first).congr fun u ↦ ?_
  apply congrArg (Value.vec (m u + 1))
  funext i
  cases i using Fin.cases
  · rw [Fin.cons_zero]
    apply congrArg Value.rats
    ext j; simp [LP.border]
  · rw [Fin.cons_succ]
    apply congrArg Value.rats
    ext j; simp [LP.border]

end GroupOptimization.GroupSFM.Machine.Run

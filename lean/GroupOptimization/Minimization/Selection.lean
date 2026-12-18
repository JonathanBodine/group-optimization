import GroupOptimization.Minimization.Cube

/-!
# Deterministic selection and arithmetic on arrays

A nonempty predicate on indices is resolved by selecting its greatest witness.
The program tests each candidate and all rivals, then sums the surviving indices.
-/

namespace GroupOptimization.GroupSFM.Machine

open scoped Classical

variable {m : ℕ}

noncomputable def pick {P : Fin m → Prop} (h : ∃ i, P i) : Fin m :=
  (Finset.univ.filter P).max' (by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

theorem pick_spec {P : Fin m → Prop} (h : ∃ i, P i) : P (pick h) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

theorem le_pick {P : Fin m → Prop} (h : ∃ i, P i) {i} (hi : P i) : i ≤ pick h :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

private theorem pick_iff {P : Fin m → Prop} (h : ∃ i, P i) (i : Fin m) :
    (P i ∧ ∀ j, P j → j ≤ i) ↔ i = pick h :=
  ⟨fun t ↦ le_antisymm (le_pick h t.1) (t.2 _ (pick_spec h)),
    fun e ↦ e.symm ▸ ⟨pick_spec h, fun _ ↦ le_pick h⟩⟩

namespace Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {x y : Ω → ℚ} {P : Ω → Prop} [DecidablePred P]

theorem negQ (hx : SP E (fun u ↦ .rat (x u))) : SP E (fun u ↦ .rat (-x u)) :=
  ((zeroQ E).subQ hx).congr fun _ ↦ by simp

theorem minQ (hx : SP E (fun u ↦ .rat (x u))) (hy : SP E (fun u ↦ .rat (y u))) :
    SP E (fun u ↦ .rat (min (x u) (y u))) :=
  ((hx.leQ hy).ite hx hy).congr fun _ ↦ by rw [min_def]; split <;> rfl

theorem invQ (hx : SP E (fun u ↦ .rat (x u))) (h : ∀ u, x u ≠ 0) :
    SP E (fun u ↦ .rat (x u)⁻¹) :=
  ((oneQ E).divQ hx h).congr fun _ ↦ by simp

theorem iteQ (h : SP E (fun u ↦ .bit (decide (P u))))
    (hx : SP E (fun u ↦ .rat (x u))) (hy : SP E (fun u ↦ .rat (y u))) :
    SP E (fun u ↦ .rat (if P u then x u else y u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl

theorem iteIdx {x y : Ω → ℕ} (h : SP E (fun u ↦ .bit (decide (P u))))
    (hx : SP E (fun u ↦ .idx (x u))) (hy : SP E (fun u ↦ .idx (y u))) :
    SP E (fun u ↦ .idx (if P u then x u else y u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl

theorem branchOn {x : Ω → Value} {Q : Ω → ℕ → Prop}
    (h : SP E (fun u ↦ .bit (decide (P u))))
    (yes : ∀ D : Env {u // P u}, Lift D E Subtype.val → Run D (fun u ↦ x u.1) (fun u ↦ Q u.1))
    (no : ∀ D : Env {u // ¬ P u}, Lift D E Subtype.val → Run D (fun u ↦ x u.1) (fun u ↦ Q u.1)) :
    Run E x Q :=
  h.branch (yes _ (E.on_lift _)) (no _ (E.on_lift _))

variable {R : ∀ u, Fin (n u) → Prop} [∀ u, DecidablePred (R u)]

theorem selectIndex (hn : SP E (fun u ↦ .idx (n u))) (hex : ∀ u, ∃ i, R u i)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .idx (pick (hex u)).val) := by
  have hv := hn.vec (x := fun u i ↦ .bit (decide (R u i))) body
  refine hv.share fun D l h _ ↦ ?_
  let f := fun u (i : Fin (n u)) ↦ if R u i ∧ ∀ j, R u j → j ≤ i then i.val else 0
  refine ((hn.pull l).sumIdx (x := f) ?_).congr ?_
  · intro F r hi
    have hp := h.pull r
    have hall := hp.len.all (R := fun i j ↦ R i.1 j → j ≤ i.2) ?_
    · exact ((hp.get (i := fun i ↦ i.2) hi).conj hall).iteIdx hi (.zero F)
    · intro H s hj
      exact ((hp.pull s).get (i := fun j ↦ j.2) hj).imp
        ((hj.le (hi.pull s)).iff fun _ ↦ Iff.rfl)
  · intro u
    have he (i) := pick_iff (hex u) i
    simp [f, he]

end Run

end GroupOptimization.GroupSFM.Machine

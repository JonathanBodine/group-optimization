import GroupOptimization.Tape.Bits

/-!
# Total operations on list segments

Truncate at the actual end on short lists. An out-of-range access
takes an explicit fallback branch without performing an invalid read.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {A : Ω → Type*} {e : ∀ u, A u → Value} {x : ∀ u, List (A u)} {a : ∀ u, A u}

theorem listDrop (hx : SP E (fun u ↦ .list (e u) (x u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list (e u) ((x u).drop (n u))) := by
  have h : SP E (fun u ↦ .idx ((x u).drop (n u)).length) :=
    (hx.len.sub hn).congr fun _ ↦ by rw [List.length_drop]
  refine h.vec fun _ l hi ↦ ?_
  let j := fun i : Steps (fun u ↦ ((x u).drop (n u)).length) ↦
    (⟨n i.1 + i.2.val, by
      have h := i.2.isLt
      simp only [List.length_drop] at h
      omega⟩ : Fin (x i.1).length)
  exact ((hx.pull l).listGet (i := j) ((hn.pull l).add hi)).congr fun _ ↦ by
    simp only [List.get_eq_getElem, List.getElem_drop, j]

theorem listTail (hx : SP E (fun u ↦ .list (e u) (x u))) :
    SP E (fun u ↦ .list (e u) (x u).tail) :=
  (hx.listDrop (one E)).congr fun _ ↦ by rw [List.drop_one]

theorem listTake (hx : SP E (fun u ↦ .list (e u) (x u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list (e u) ((x u).take (n u))) := by
  have h : SP E (fun u ↦ .idx ((x u).take (n u)).length) :=
    (hx.len.sub (hx.len.sub hn)).congr fun _ ↦ by
      rw [List.length_take]
      congr 1
      omega
  refine h.vec fun _ l hi ↦ ?_
  let j := fun i : Steps (fun u ↦ ((x u).take (n u)).length) ↦
    (⟨i.2.val, by
      have h := i.2.isLt
      simp only [List.length_take] at h
      omega⟩ : Fin (x i.1).length)
  exact ((hx.pull l).listGet (i := j) hi).congr fun _ ↦ by
    simp only [List.get_eq_getElem, List.getElem_take, j]

theorem listAt (hx : SP E (fun u ↦ .list (e u) (x u)))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ e u ((x u)[n u]?.getD (a u))) := by
  apply (hn.lt hx.len).branch
  · have l := E.on_lift fun u ↦ n u < (x u).length
    exact ((hx.pull l).listGet (i := fun i ↦ ⟨_,i.2⟩) (hn.pull l)).congr fun i ↦ by
      rw [List.getElem?_eq_getElem i.2]
      rfl
  · exact (ha.pull (E.on_lift fun u ↦ ¬ n u < (x u).length)).congr fun i ↦ by
      rw [List.getElem?_eq_none (le_of_not_gt i.2)]
      rfl

theorem listHead (hx : SP E (fun u ↦ .list (e u) (x u)))
    (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ e u ((x u).headD (a u))) :=
  (hx.listAt (zero E) ha).congr fun u ↦ by cases x u <;> rfl

end GroupOptimization.GroupSFM.Machine.Run

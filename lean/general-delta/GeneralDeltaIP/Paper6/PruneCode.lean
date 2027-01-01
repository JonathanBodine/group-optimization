import GeneralDeltaIP.Paper6.Prune

/-! # Finding and removing zero-label intervals with the tabulated addition law -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Prune

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine Finset
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {k m : Ω → ℕ} {u v : ∀ t, Fin (k t)}
    {S T : ∀ t, Finset (Fin (k t))} {G : Ω → Type} [∀ t, AddCommGroup (G t)]
    {e : ∀ t, Fin (m t) ≃ G t} {a : ∀ t, Fin (k t) → G t}

theorem diffCode (s : SP E (fun t ↦ .mask (S t))) (r : SP E (fun t ↦ .mask (T t))) :
    SP E (fun t ↦ .mask (S t \ T t)) := by
  refine s.len.vec fun D l j ↦ ?_
  exact (((s.pull l).mem j).conj ((r.pull l).mem j).neg).iff fun _ ↦ mem_sdiff.symm

theorem uptoCode (s : SP E (fun t ↦ .mask (S t))) (i : SP E (fun t ↦ .idx (u t).val)) :
    SP E (fun t ↦ .mask (upto (S t) (u t))) := by
  refine s.len.vec fun D l j ↦ ?_
  refine (((s.pull l).mem j).conj ((i.pull l).lt j).neg).iff fun _ ↦ ?_
  rw [upto,mem_filter,not_lt]
  rfl

theorem clipCode (s : SP E (fun t ↦ .mask (S t))) (i : SP E (fun t ↦ .idx (u t).val))
    (j : SP E (fun t ↦ .idx (v t).val)) :
    SP E (fun t ↦ .mask (clip (S t) (u t) (v t))) := by
  have b := uptoCode s j
  refine ((i.lt j).ite (diffCode b (uptoCode s i)) b).congr fun t ↦ ?_
  simp only [clip,Fin.lt_def]
  split <;> rfl

theorem freeCode (g : SP E (fun t ↦ .group (e t))) (x : SP E (fun t ↦ .labels (e t) (a t)))
    (s : SP E (fun t ↦ .mask (S t))) (i : SP E (fun t ↦ .idx (u t).val))
    (j : SP E (fun t ↦ .idx (v t).val)) :
    SP E (fun t ↦ .bit (decide (free (a t) (S t) (u t) (v t)))) := by
  have b := g.labelSum x (clipCode s i j)
  exact ((s.mem j).conj (b.elementEq g.fst)).iff fun _ ↦ Iff.rfl

theorem hasCode (g : SP E (fun t ↦ .group (e t))) (x : SP E (fun t ↦ .labels (e t) (a t)))
    (s : SP E (fun t ↦ .mask (S t))) (i : SP E (fun t ↦ .idx (u t).val)) :
    SP E (fun t ↦ .bit (decide (∃ j, free (a t) (S t) (u t) j))) :=
  s.len.any fun _ l j ↦ freeCode (g.pull l) (x.pull l) (s.pull l) (i.pull l) j

theorem trialCode (g : SP E (fun t ↦ .group (e t))) (x : SP E (fun t ↦ .labels (e t) (a t)))
    (s : SP E (fun t ↦ .mask (S t))) : SP E (fun t ↦ .mask (trial (a t) (S t))) := by
  let P := fun t ↦ ∃ i j, free (a t) (S t) i j
  have h : SP E (fun t ↦ .bit (decide (P t))) :=
    s.len.any fun _ l i ↦ hasCode (g.pull l) (x.pull l) (s.pull l) i
  refine h.branchOn ?_ ?_
  · intro D l
    have a' := x.pull l
    have S' := s.pull l
    have g' := g.pull l
    have i : SP D (fun t ↦ .idx (pick t.property).val) :=
      S'.len.selectIndex (fun t ↦ t.property) fun _ r p ↦
        hasCode (g'.pull r) (a'.pull r) (S'.pull r) p
    have j : SP D (fun t ↦ .idx (pick (pick_spec t.property)).val) :=
      S'.len.selectIndex (fun t ↦ pick_spec t.property) fun _ r p ↦
        freeCode (g'.pull r) (a'.pull r) (S'.pull r) (i.pull r) p
    exact (diffCode S' (clipCode S' i j)).congr fun t ↦ by rw [trial,dite_eq_left t.property]
  intro D l
  exact (s.pull l).congr fun t ↦ by rw [trial,dite_eq_right t.property]

theorem slimCode (g : SP E (fun t ↦ .group (e t))) (x : SP E (fun t ↦ .labels (e t) (a t)))
    (s : SP E (fun t ↦ .mask (S t))) : SP E (fun t ↦ .mask (slim (a t) (S t) (k t))) := by
  let state := fun t j ↦ Value.mask (slim (a t) (S t) j)
  have store : Storage E k state (fun _ _ _ ↦ True) := by
    constructor
    · exact (s.words.pull Sigma.fst).mono fun _ ↦ by simp [state,Value.mask,Value.words]
    exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦ by simp [state,Value.mask,Value.width]
  refine s.len.fold (s := state) s store fun F l _ h ↦ ?_
  exact trialCode (E := F) (S := fun i ↦ slim (a i.1) (S i.1) i.2.val)
    (g.pull l) (x.pull l) h

end GroupOptimization.GeneralDeltaIP.Paper.S6.Prune

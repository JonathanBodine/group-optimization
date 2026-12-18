import GroupOptimization.Minimization.Heights
import GroupOptimization.Minimization.Seed.Bits
import GroupOptimization.Minimization.Seed.Flat

namespace GroupOptimization.GroupSFM.Machine.Seed

namespace Run

open GroupOptimization.GroupSFM.Height

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
variable {R : ∀ u, Fin (n u) → Prop} [∀ u, DecidablePred (R u)]

theorem selectIndex (hn : SP E (fun u ↦ .idx (n u))) (hex : ∀ u, ∃ i, R u i)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .idx (Machine.pick (hex u)).val) := by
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
    have he (i : Fin (n u)) : (R u i ∧ ∀ j, R u j → j ≤ i) ↔ i = Machine.pick (hex u) :=
      ⟨fun t ↦ le_antisymm (le_pick _ t.1) (t.2 _ (pick_spec _)),
        fun e ↦ e.symm ▸ ⟨pick_spec _, fun _ ↦ le_pick _⟩⟩
    simp [f, he]


end

section
variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {i : ∀ u, Fin (k u)} {v : ∀ u, Fin (n u)}
variable {j : ∀ u, Fin (k u * n u)} {Y : ∀ u, Finset (Fin (k u * n u))}
variable {A : ∀ u, List (Fin (n u) × Fin (n u))}

theorem packIndex (hn : SP E (fun u ↦ .idx (n u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .idx (pack (i u) (v u)).val) :=
  (hv.add (hn.mul hi)).congr fun _ ↦ by rw [pack, finProdFinEquiv_apply_val]

theorem sliceMask (hn : SP E (fun u ↦ .idx (n u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hy : SP E (fun u ↦ .mask (Y u))) :
    SP E (fun u ↦ .mask (slice (Y u) (i u))) := by
  refine hn.mask fun _ l hv ↦ ?_
  exact ((hy.pull l).mem ((hn.pull l).packIndex (hi.pull l) hv)).iff fun _ ↦ mem_slice.symm

private theorem unpack_iff {n k : ℕ} (v : Fin n) (j : Fin (k*n)) :
    (∃ i : Fin k, pack i v = j) ↔ v = (finProdFinEquiv.symm j).2 := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [pack, Equiv.symm_apply_apply]
  · rintro rfl
    exact ⟨(finProdFinEquiv.symm j).1, finProdFinEquiv.apply_symm_apply j⟩

theorem unpackVertex (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (finProdFinEquiv.symm (j u)).2.val) := by
  let R := fun u (v : Fin (n u)) ↦ ∃ i : Fin (k u), pack i v = j u
  have hex : ∀ u, ∃ v, R u v := fun u ↦ ⟨_, (unpack_iff _ _).mpr rfl⟩
  refine (hn.selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro _ l hv
    refine (hk.pull l).any (R := fun v i ↦ pack i v.2 = j v.1) ?_
    intro _ r hi
    exact ((hn.pull (r.trans l)).packIndex hi (hv.pull r)).eqFin (hj.pull (r.trans l))
  rw [(unpack_iff _ _).mp (Machine.pick_spec (hex u))]

theorem makeDomain (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .list Value.arc (A u))) :
    SP E (fun u ↦ .presentation (domain (A u))) :=
  (no E).both ((hn.empty.both hn.empty).both ha)

theorem copyDomain (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (ha : SP E (fun u ↦ .list Value.arc (A u))) :
    SP E (fun u ↦ .presentation (domain (copies (k u) (A u)))) := by
  refine (hk.mul hn).makeDomain ((hk.finRange.product ha).listMap
    (B := fun u ↦ Fin (k u * n u) × Fin (k u * n u))
    (f := fun _ a ↦ (pack a.1 a.2.1, pack a.1 a.2.2)) ?_)
  intro _ l h
  exact ((hn.pull l).packIndex h.fst h.snd.fst).both ((hn.pull l).packIndex h.fst h.snd.snd)


end

section
variable {Ω : Type*} {E : Env Ω} {n m k : Ω → ℕ} {G : Ω → Type*}
variable [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)]
variable {e : ∀ u, Fin (m u) ≃ G u} {a b : ∀ u, G u}
variable {L : ∀ u, IndexedLabels (n u)} {o : ∀ u, Fin (n u)}

/-- Solve i+b=a using only charged additions and comparisons. -/
theorem groupSub (ht : SP E (fun u ↦ .group (e u))) (ha : SP E (fun u ↦ .element (e u) (a u)))
    (hb : SP E (fun u ↦ .element (e u) (b u))) :
    SP E (fun u ↦ .element (e u) (a u - b u)) := by
  let R := fun u i ↦ e u i + b u = a u
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨(e u).symm (a u - b u), by simp [R]⟩
  refine (ht.snd.len.selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro D l hi
    have hx : SP D (fun i ↦ .element (e i.1) (e i.1 i.2)) :=
      hi.congr fun _ ↦ by simp [Value.element]
    exact (((ht.pull l).plus hx (hb.pull l)).eqFin (ha.pull l)).iff fun _ ↦ by simp [R]
  have he : e u (Machine.pick (hex u)) = a u - b u := eq_sub_iff_add_eq.mpr (pick_spec (hex u))
  rw [← he]
  simp [Value.element]

theorem groupOrder (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .idx (Fintype.card (L u).G)) :=
  hl.fst.snd.len.congr fun _ ↦ by rw [IndexedLabels.order]

theorem adjustedLabels (hl : SP E (fun u ↦ (L u).input))
    (ho : SP E (fun u ↦ .idx (o u).val)) :
    SP E (fun u ↦ .labels (L u).e (Height.adjusted (o u) (L u).g)) := by
  have ht := hl.fst
  have hg := hl.snd.fst
  have hs := ht.labelSum hg hg.len.univ
  refine hg.len.vec fun D l hi ↦ ?_
  have ha := (hg.pull l).get (i := fun i ↦ i.2) hi
  have hb : SP D (fun i ↦ .element (L i.1).e
      (if i.2 = o i.1 then ∑ v, (L i.1).g v else 0)) := by
    exact ((hi.eqFin (ho.pull l)).ite (hs.pull l) (ht.fst.pull l)).congr fun _ ↦ by
      split <;> rfl
  exact (ht.pull l).groupSub ha hb

theorem stacked (hl : SP E (fun u ↦ (L u).input)) (hk : SP E (fun u ↦ .idx (k u)))
    (ho : SP E (fun u ↦ .idx (o u).val)) :
    SP E (fun u ↦ ((L u).stacked (k u) (o u)).input) := by
  have hn := hl.snd.fst.len
  have hg := hl.adjustedLabels ho
  refine hl.fst.both ((?_ : SP E (fun u ↦ .labels (L u).e (copyLabels (k u) (o u) (L u).g))).both
    hl.snd.snd)
  refine (hk.mul hn).vec fun _ l hj ↦ ?_
  exact (hg.pull l).get (i := fun j ↦ (finProdFinEquiv.symm j.2).2)
    ((hn.pull l).unpackVertex (hk.pull l) hj)


end

end Run

end GroupOptimization.GroupSFM.Machine.Seed

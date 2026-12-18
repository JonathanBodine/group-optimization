import GroupOptimization.Minimization.LayerPrograms

/-!
# Programs for the labels of the independent layers

Subtract the sum of all vertex labels at the anchor. A subtraction in
the group is implemented by searching the supplied addition table.
-/

namespace GroupOptimization.GroupSFM

open Machine Height

def IndexedLabels.stacked {n : ℕ} (L : IndexedLabels n) (k : ℕ) (o : Fin n) :
    IndexedLabels (k*n) :=
  ⟨L.m, L.G, L.add, L.e, copyLabels k o L.g, L.r⟩

namespace Machine.Run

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
  have he : e u (pick (hex u)) = a u - b u := eq_sub_iff_add_eq.mpr (pick_spec (hex u))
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

end Machine.Run

end GroupOptimization.GroupSFM

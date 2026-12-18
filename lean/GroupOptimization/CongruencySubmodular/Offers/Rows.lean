import GroupOptimization.CongruencySubmodular.Offers.Ranked

namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : ℕ}
variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {e : Fin (Fintype.card G) ≃ G}
variable {X : ∀ u, Finset (Fin (n u))}

def want (e : Fin (Fintype.card G) ≃ G) (a : Option G) :=
  Value.pair (.bit a.isSome) (.element e (a.getD 0))

def spec (e : Fin (Fintype.card G) ≃ G) {k : ℕ} (a : Plan G k) :=
  Value.vec k fun i ↦ want e (a i)

def groupList (e : Fin (Fintype.card G) ≃ G) := (List.finRange _).map e

omit [DecidableEq G] in
theorem planList (hk : SP E (fun u ↦ .idx (k u)))
    (ht : SP E (fun _ ↦ .group e)) (m : ℕ) :
    SP E (fun u ↦ .list (spec e) (plans (groupList e) (k u) m)) := by
  induction m with
  | zero =>
    have a : SP E (fun u ↦ spec e (fun _ : Fin (k u) ↦ none)) := by
      exact hk.vec fun D l _ ↦ (Run.no D).both (ht.fst.pull l)
    exact Run.singleton (A := fun u ↦ Plan G (k u)) (a := fun _ _ ↦ none)
      (e := fun _ ↦ spec e) a
  | succ m ih =>
    have g : SP E (fun _ ↦ .list (.element e) (groupList e)) := by
      refine ht.snd.len.finRange.listMap (f := fun _ ↦ e) (d := fun _ ↦ .element e) ?_
      intro D l hi
      exact hi.congr fun _ ↦ by simp [Value.element]
    refine ih.append (((g.product hk.finRange).product ih).listMap
      (f := fun _ a ↦ Offers.set a.1.1 a.1.2 a.2) (d := fun _ ↦ spec e) ?_)
    intro D l ha
    refine (hk.pull l).vec fun F s hj ↦ ?_
    have t := hj.eqFin (ha.fst.snd.pull s)
    have old := (ha.snd.pull s).get (i := fun j ↦ j.2) hj
    refine (t.ite ((Run.yes F).both (ha.fst.fst.pull s)) old).congr ?_
    intro i
    unfold Offers.set
    split <;> rfl

end

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {X : ∀ u, Finset (Fin (n u))}
variable {G : Ω → Type} [∀ u, AddCommGroup (G u)] [∀ u, Fintype (G u)]
variable [∀ u, DecidableEq (G u)] {d : Ω → ℕ} {e : ∀ u, Fin (Fintype.card (G u)) ≃ G u}

omit [∀ u, AddCommGroup (G u)] in
theorem sameG {a b : ∀ u, G u} (ha : SP E (fun u ↦ .element (e u) (a u)))
    (hb : SP E (fun u ↦ .element (e u) (b u))) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  (ha.eqFin (n := fun u ↦ Fintype.card (G u)) (i := fun u ↦ (e u).symm (a u))
    (j := fun u ↦ (e u).symm (b u)) hb).iff fun u ↦ (e u).symm.injective.eq_iff

omit [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)] in
theorem pattern {T : ∀ u, Tables.Table (Fin (n u)) (G u) ℚ (d u)}
    (hx : SP E (fun u ↦ .mask (X u))) (ht : SP E (fun u ↦ tableInput (e u) (T u))) :
    SP E (fun u ↦ .vec (d u) fun i ↦ .idx ((T u).pattern (X u) i)) := by
  refine ht.fst.len.vec fun D l hi ↦ ?_
  have chain := (ht.fst.pull l).get (i := fun i ↦ i.2) hi
  refine ((hx.pull l).len.mask (X := fun i : Steps d ↦ X i.1 ∩ ((T i.1).chains i.2).toFinset) ?_).card
  intro F s hj
  have test := (chain.pull s).len.any
    (R := fun j t ↦ (((T j.1.1).chains j.1.2).get t) = j.2) ?_
  · exact (((hx.pull (s.trans l)).mem hj).conj test).iff fun j ↦ by
      simp [List.mem_iff_get]
  · intro H t hi'
    have item := ((chain.pull s).pull t).get (i := fun z ↦ z.2) hi'
    exact item.eqFin (hj.pull t)

theorem permitted {a : ∀ u, Option (G u)} {b : ∀ u, G u × ℚ}
    (ha : SP E (fun u ↦ want (e u) (a u))) (hb : SP E (fun u ↦ optionInput (e u) (b u))) :
    Enc E (fun u ↦ Value.element (e u)) (fun u ↦ filterOne (a u) (b u)) := by
  have test := (ha.fst.falsity.disj (sameG (e := e) (a := fun u ↦ (a u).getD 0)
    (b := fun u ↦ (b u).1) ha.snd hb.fst)).iff (B := fun u ↦ permit (a u) (b u).1)
      fun u ↦ by cases a u <;> simp [permit]
  have valid := full (e := fun u ↦ Value.element (e u)) (x := fun u ↦ (b u).1) hb.fst hb.snd
  refine (test.ite valid (empty E (fun u ↦ Value.element (e u)))).congr fun u ↦ ?_
  dsimp only [filterOne]
  split <;> rfl

theorem priceRow {a : ∀ u, Option (G u)} {s : ∀ u, Row (G u) ℚ (d u)} {p : ∀ u, Fin (d u) → ℕ}
    (ha : SP E (fun u ↦ want (e u) (a u))) (hs : SP E (fun u ↦ rowInput (e u) (s u)))
    (hp : SP E (fun u ↦ .vec (d u) fun i ↦ .idx (p u i))) (hz : SP E (fun _ ↦ .rat 0)) :
    Enc E (fun u ↦ Value.element (e u)) (fun u ↦ atRow (a u) (p u) (s u)) := by
  have same := (hp.len.all (R := fun u j ↦ (s u).lengths j = p u j)
    fun D l hi ↦ ((hs.fst.pull l).get (i := fun i ↦ i.2) hi).eq
      ((hp.pull l).get (i := fun i ↦ i.2) hi)).iff
        (B := fun u ↦ (s u).lengths = p u) fun _ ↦ funext_iff.symm
  have head := Run.singleton (A := fun u ↦ G u × ℚ)
    (e := fun u ↦ optionInput (e u)) (a := fun u ↦ ((s u).defaultLabel,0)) (hs.snd.fst.both hz)
  have row : SP E (fun u ↦ .list (optionInput (e u)) (((s u).defaultLabel,0)::(s u).others)) :=
    head.append hs.snd.snd
  have h := row.listMap (f := fun u ↦ filterOne (a u)) (d := fun u ↦ enc (Value.element (e u)))
    (fun _ l b ↦ permitted (ha.pull l) b)
  refine (same.ite (chooseBest h) (empty E (fun u ↦ Value.element (e u)))).congr fun u ↦ ?_
  dsimp only [atRow]
  split <;> rfl

theorem bid {T : ∀ u, Tables.Table (Fin (n u)) (G u) ℚ (d u)} {a : ∀ u, Option (G u)}
    (hx : SP E (fun u ↦ .mask (X u))) (ht : SP E (fun u ↦ tableInput (e u) (T u)))
    (ha : SP E (fun u ↦ want (e u) (a u))) (hz : SP E (fun _ ↦ .rat 0)) :
    Enc E (fun u ↦ Value.element (e u)) (fun u ↦ offer (X u) (T u) (a u)) := by
  have hp := pattern hx ht
  have rows : SP E (fun u ↦ .list (rowInput (e u)) (T u).rows) := ht.snd
  exact chooseBest (rows.listMap (f := fun u ↦ atRow (a u) ((T u).pattern (X u)))
    (d := fun u ↦ enc (Value.element (e u))) fun _ l h ↦ priceRow (ha.pull l) h (hp.pull l) (hz.pull l))

end GroupOptimization.GroupSFM.Machine.Seed.Bids

import GroupOptimization.CongruencySubmodular.Offers.Solve

/-! # Reading the group and enumerating sparse plans at runtime -/

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

variable {Ω : Type*} {E : Env Ω} {k : Ω → ℕ} {G : Ω → Type}
variable [∀ u, AddCommGroup (G u)] [∀ u, Fintype (G u)]
variable {e : ∀ u, Fin (Fintype.card (G u)) ≃ G u}

/-- The group identity is the only idempotent. -/
theorem readGroup (ht : SP E (fun u ↦ .fixedTable (e u))) :
    SP E (fun u ↦ .group (e u)) := by
  let R := fun u i ↦ (e u).symm (e u i + e u i) = i
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨(e u).symm 0, by simp [R]⟩
  refine (ht.len.selectIndex (R := R) hex ?_).both ht |>.congr ?_
  · intro D l hi
    have row := (ht.pull l).get (i := fun i ↦ i.2) hi
    exact (row.get (i := fun i ↦ i.2) hi).eqFin hi
  · intro u
    have h : R u (Machine.pick (hex u)) := pick_spec _
    have h0 : e u (Machine.pick (hex u)) = 0 := by simpa [R, Equiv.symm_apply_eq] using h
    have hi : Machine.pick (hex u) = (e u).symm 0 := by rw [← h0, Equiv.symm_apply_apply]
    rw [hi]
    rfl

private theorem planLength {A : Type} (g : List A) (s m : ℕ) :
    (plans g s m).length = (g.length * s + 1)^m := by
  induction m with
  | zero => simp [plans]
  | succ m ih =>
    simp only [plans, List.length_append, List.length_map, List.length_product,
      List.length_finRange, ih]
    rw [pow_succ', add_mul, one_mul, add_comm]

set_option maxHeartbeats 800000 in
theorem allPlans (hk : SP E (fun u ↦ .idx (k u)))
    (ht : SP E (fun u ↦ .group (e u)))
    (size : Time E.N (fun u ↦ (Fintype.card (G u) * k u + 1)^Fintype.card (G u))) :
    SP E (fun u ↦ .list (spec (e u)) (plans (groupList (e u)) (k u) (Fintype.card (G u)))) := by
  let m := fun u ↦ Fintype.card (G u)
  let state := fun u j ↦ Value.list (spec (e u)) (plans (groupList (e u)) (k u) j)
  have hm := ht.snd.len
  have store : Storage E m state (fun _ _ _ ↦ True) := by
    constructor
    · have w := sizeVol hk.idx_time (pairVol (.const 1) hm.idx_time)
      refine ((sizeVol size w).pull Sigma.fst).mono fun i ↦ ?_
      have hl : (plans (groupList (e i.1)) (k i.1) i.2.val).length ≤
          (m i.1 * k i.1 + 1)^m i.1 := by
        rw [planLength,groupList,List.length_map,List.length_finRange]
        exact Nat.pow_le_pow_right (by omega) i.2.isLt.le
      apply (Value.list_words (w := vol (k i.1) (1 + m i.1 + 1)) ?_).trans
      · exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_right _ hl) hl)
      · exact fun a _ ↦ vector le_rfl fun j ↦ pw le_rfl (groupWords _ _)
    · exact (Small.const 0).mono fun i ↦ Value.list_width fun _ _ ↦
        Finset.sup_le fun _ _ ↦ le_rfl
  refine hm.fold (s := state) ?_ store ?_
  · have a : SP E (fun u ↦ spec (e u) (fun _ : Fin (k u) ↦ none)) :=
      hk.vec fun D l _ ↦ (Run.no D).both (ht.fst.pull l)
    exact Run.singleton (A := fun u ↦ Plan (G u) (k u)) (a := fun _ _ ↦ none)
      (e := fun u ↦ spec (e u)) a
  · intro D l _ ih
    have g : SP E (fun u ↦ .list (.element (e u)) (groupList (e u))) := by
      refine ht.snd.len.finRange.listMap (f := fun u ↦ e u) (d := fun u ↦ .element (e u)) ?_
      intro F r hi
      exact hi.congr fun _ ↦ by simp [Value.element]
    unfold state at ih ⊢
    refine ih.append ((((g.product hk.finRange).pull l).product ih).listMap
      (f := fun _ a ↦ Offers.set a.1.1 a.1.2 a.2) (d := fun i ↦ spec (e i.1)) ?_)
    intro F r ha
    refine (hk.pull (r.trans l)).vec fun H s hj ↦ ?_
    have t := hj.eqFin (ha.fst.snd.pull s)
    have old := (ha.snd.pull s).get (i := fun j ↦ j.2) hj
    refine (t.ite ((Run.yes H).both (ha.fst.fst.pull s)) old).congr ?_
    intro i
    unfold Offers.set
    split <;> rfl

end GroupOptimization.GroupSFM.Machine.Seed.Bids

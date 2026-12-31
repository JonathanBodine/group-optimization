import GeneralDeltaIP.FlowRepair.Network

/-! # Projecting disjoint obstructions to the original terminal sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

namespace Roots

variable {U : Finset E}

private def physical (X : Finset (State J.Wide)) :=
  univ.filter fun v ↦ ∃ b, J.embed (v,b) ∈ X

omit [AddCommGroup G] in
private theorem obstruction {X : Finset (State J.Wide)}
    (bad : (lift (Set.range (R.network U))).Bad X) : ¬ balance J.A (physical X) := by
  rintro ⟨c,co⟩
  let common (i : Fin J.s) := decide
    (∃ k v a, J.A i k = some (v,a) ∧ v ∈ physical X ∧ c v = a)
  have eq (p : J.Slot) (hp : (loc p).1 ∈ physical X) :
      common p.val.1 = (c (loc p).1 == (loc p).2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [common,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨k,v,a,hk,hv,e⟩
      have := co _ _ _ _ _ (loc p).1 (loc p).2 hk (at_loc p) hv hp
      simpa [e] using this.symm
    exact fun h ↦ ⟨p.val.2,_,_,at_loc p,hp,h⟩
  let color : J.Wide → Bool := Sum.elim c fun p ↦ common p.val.1
  let tag (x : State J.Wide) := (color x.1 == x.2)
  have eq_conn (p : J.Slot) (b : Bool) (hp : (loc p).1 ∈ physical X) :
      tag (join p b).tail = tag (join p b).head := by
    cases b <;> simp [tag,color,join,port,embed,mate,eq p hp]
    cases c (loc p).1 <;> cases (loc p).2 <;> rfl
  have edge (i : J.Edge U) (sub : ∃ b, ((R.network U i).head.1,b) ∈ X) :
      tag (R.network U i).tail = tag (R.network U i).head := by
    cases i with
    | inl u => rfl
    | inr e =>
      obtain ⟨p,b⟩ := e
      apply eq_conn
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      cases b <;> simpa [network,join,embed,mate] using sub
  have step {x y} (hx : x ∈ X) (hy : y ∈ X) (i : J.Edge U)
      (go : (R.network U i).Goes x y) : tag x = tag y := by
    rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge i ⟨_,hy⟩
    have := edge i ⟨_,hx⟩
    have flip (x : State J.Wide) : tag (mate x) = !tag x := by
      rcases x with ⟨v,_|_⟩ <;> simp [tag,mate]
    rw [flip,flip,this]
  have walk {x y k} (p : (lift (Set.range (R.network U))).Walk X k x y) :
      x ∈ X ∧ tag x = tag y := by
    induction p with
    | here hx => exact ⟨hx,rfl⟩
    | step hx e _ ih =>
      refine ⟨hx,Eq.trans ?_ ih.2⟩
      rcases e with ⟨_,⟨i,rfl⟩,go|go⟩
      · exact step hx ih.1 i go
      exact (step ih.1 hx i go).symm
  obtain ⟨_,⟨v,b⟩,_,_,_,path⟩ := bad
  have impossible := (walk path).2
  cases b <;> cases hv : color v <;> simp [tag,lift,mate,hv] at impossible

omit [AddCommGroup G] in
private theorem present {X : Finset (State J.Wide)} {v : Fin J.n}
    (stable : (lift (Set.range (R.network U))).Stable X)
    (hv : v ∈ physical X) : J.embed (v,true) ∈ X := by
  obtain ⟨_|_,h⟩ := (mem_filter.mp hv).2
  · exact stable _ h
  exact h

theorem packed (R : J.Roots E) (U : Finset E) (h : J.Ready r) :
    (lift (Set.range (R.network U))).Pack univ r := by
  intro A bad dis
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  apply h.valid.packed (fun i ↦ physical (e i).val)
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    have diff : (e i).val ≠ (e j).val := fun he ↦ ne (e.injective (Subtype.ext he))
    exact disjoint_left.mp (dis _ (e i).property _ (e j).property diff)
      (present (bad _ (e i).property).2.1 hi) (present (bad _ (e j).property).2.1 hj)
  exact fun i ↦ obstruction (bad _ (e i).property).2.2

end Roots

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

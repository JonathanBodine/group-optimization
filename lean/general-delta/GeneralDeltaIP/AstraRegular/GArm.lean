import GeneralDeltaIP.AstraRegular.GCost

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

/-- First contact with a competing solution. The initial track is free off
its final vertex, starts at an unused terminal, and has cost zero. -/
structure Contact (D A B : Set V) (r : Track G w) : Prop extends Marked D A r where
  zero : r.bill = 0
  out : r.x ∉ B
  hit : r.y ∈ B
  onlyHit : r.S ∩ B ⊆ {r.y}

variable {r t : Track G w} {B : Set V}

theorem Contact.clean (h : Contact D A B r) {S : Set V} (s : S ⊆ B)
    (o : r.y ∉ S) : Disjoint r.S S := by
  apply Set.disjoint_left.mpr
  intro u hu hS
  exact o ((show u = r.y from h.onlyHit ⟨hu,s hS⟩) ▸ hS)

theorem Contact.arm (h : Contact D A B r) (sel : Selective G A p w)
    {x d S n} (q : Trip G w x r.y d S n) (s : S ⊆ B) :
    Trip G w r.x x (r.gain + -d) (r.S ∪ S) n := by
  have m := r.trip.merge (q.reverse sel.sym) (Set.inter_subset_inter_right _ s |>.trans h.onlyHit)
  rwa [h.zero,zero_add] at m

theorem Contact.different (h : Contact D A B r) (sel : Selective G A p w)
    {x d S n} (q : Trip G w x r.y d S n) (s : S ⊆ B) (hx : x ∈ A) (zero : n = 0) :
    p r.x + r.gain ≠ p x + d := by
  subst n
  intro eq
  apply sel.different (h.arm sel q s) h.start hx (fun e ↦ h.out (e.symm ▸ s q.left))
  rw [← add_assoc,eq,add_neg_cancel_right]

theorem Contact.matched (h : Contact D A B r) (sel : Selective G A p w)
    {x d S n} (q : Trip G w x r.y d S n) (s : S ⊆ B) (sub : S ⊆ D) (hx : x ∈ A)
    (only : ∀ u ∈ A, u ∈ S → u = x) (diff : p r.x + r.gain ≠ p x + d) :
    Matched D A p ⟨_,_,_,_,_,h.arm sel q s⟩ := by
  refine ⟨⟨Set.union_subset h.sub sub,h.start,?_⟩,hx,?_⟩
  · intro u hu hS
    rcases hS with hr | ht
    · rcases h.only _ hu hr with e|e
      · exact .inl e
      · exact .inr (only _ hu (e.symm ▸ q.right))
    · exact .inr (only _ hu ht)
  · change p r.x + (r.gain + -d) ≠ p x
    rw [← add_assoc, ← sub_eq_add_neg, ne_eq, sub_eq_iff_eq_add]
    exact diff

/-- Replace a matched track by the new prefix and one of the two arms.
An arm of cost zero is preferred. Both cannot have cost zero since the
initial system pairs terminals uniquely. -/
theorem Contact.repair (h : Contact D A B r) (sel : Selective G A p w)
    (ht : Matched D A p t) (st : t.S ⊆ B) (hit : r.y ∈ t.S) :
    ∃ u : Track G w, Matched D A p u ∧ u.S ⊆ r.S ∪ t.S ∧ u.bill < t.bill := by
  obtain ⟨d,e,S,T,l,m,L,R,un,meet,gain,bill⟩ := t.trip.split hit
  have U := R.reverse sel.sym
  have s : S ⊆ t.S := un ▸ Set.subset_union_left
  have v : T ⊆ t.S := un ▸ Set.subset_union_right
  have sl := s.trans st
  have vr := v.trans st
  have bad : p t.x + d ≠ p t.y + -e := by
    intro he
    apply ht.diff
    rw [← gain,← add_assoc,he,neg_add_cancel_right]
  have nz : l ≠ 0 ∨ m ≠ 0 := by
    by_contra! eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ht.ne (sel.unique (h.arm sel L sl) (h.arm sel U vr) h.start ht.start ht.finish
      (fun e ↦ h.out (e.symm ▸ sl L.left)) (fun e ↦ h.out (e.symm ▸ vr U.left)))
  by_cases left : m ≠ 0 ∧ p r.x + r.gain ≠ p t.x + d
  · have only : ∀ u ∈ A, u ∈ S → u = t.x := by
      intro u hu hs
      rcases ht.only _ hu (s hs) with e|e
      · exact e
      subst u
      have eq : t.y = r.y := meet.subset ⟨hs,U.left⟩
      exact False.elim (left.1 (U.same eq).2.2)
    exact ⟨_, h.matched sel L sl (s.trans ht.sub) ht.start only left.2,
      Set.union_subset_union_right _ s,show l < t.bill by omega⟩
  have pos : l ≠ 0 := fun e ↦ left ⟨nz.resolve_left (not_not.mpr e), h.different sel L sl ht.start e⟩
  have diff : p r.x + r.gain ≠ p t.y + -e := by
    by_cases eq : m = 0
    · exact h.different sel U vr ht.finish eq
    intro ee
    exact left ⟨eq,fun he ↦ bad (he.symm.trans ee)⟩
  have only : ∀ u ∈ A, u ∈ T → u = t.y := by
    intro u hu hv
    rcases ht.only _ hu (v hv) with e|e
    · subst u
      have eq : t.x = r.y := meet.subset ⟨L.left,hv⟩
      exact False.elim (pos (L.same eq).2.2)
    exact e
  exact ⟨_,h.matched sel U vr (v.trans ht.sub) ht.finish only diff,
    Set.union_subset_union_right _ v,show m < t.bill by omega⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

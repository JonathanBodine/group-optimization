import GeneralDeltaIP.AstraRegular.GArm

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

structure Demo (G : Net Γ V) (w : Cost Γ V) (D A : Set V) (p : V → Γ)
    (k : ℕ) (b : V × Γ) where
  P : Pack G w D A p k
  t : Track G w
  loose : Loose D A p b t
  free : P.Free t.S

namespace Demo
variable (Q : Demo G w D A p k b)

def bill := (∑ i, (Q.P.path i).bill) + Q.t.bill

def used : Set V := Q.P.used ∪ Q.t.S

theorem card [Finite V] : (Q.used ∩ A).ncard = 2*k+1 := by
  have eq : Q.t.S ∩ A = {Q.t.x} := by
    ext x
    exact ⟨fun h ↦ Q.loose.only x h.2 h.1,
      fun e ↦ (show x = Q.t.x from e).symm ▸ ⟨Q.t.trip.left,Q.loose.start⟩⟩
  have dis := ((Q.P.free_iff _).mp Q.free).symm
  rw [used,Set.union_inter_distrib_right, Set.ncard_union_eq
    (dis.mono Set.inter_subset_left Set.inter_subset_left),Q.P.card,eq,Set.ncard_singleton]

variable {r : Track G w}

theorem cheaperLoose (h : Contact D A Q.used r) (sel : Selective G A p w)
    (max : MaximalPack G D A p k) (hit : r.y ∈ Q.t.S) :
    ∃ U : Demo G w D A p k b, U.bill < Q.bill := by
  obtain ⟨d,e,S,T,l,m,L,R,un,meet,gain,bill⟩ := Q.t.trip.split hit
  have s : S ⊆ Q.t.S := un ▸ Set.subset_union_left
  have t : T ⊆ Q.t.S := un ▸ Set.subset_union_right
  have sl : S ⊆ Q.used := s.trans Set.subset_union_right
  have free : Q.P.Free r.S := fun i ↦ h.clean
    ((Set.subset_iUnion (fun n ↦ (Q.P.path n).S) i).trans Set.subset_union_left)
    (Set.disjoint_left.mp (Q.free i) hit)
  have eq : p r.x + r.gain = p Q.t.x + d := by
    by_contra ne
    exact max.full Q.P
      (h.matched sel L sl (s.trans Q.loose.sub) Q.loose.start
        (fun u hu hv ↦ Q.loose.only _ hu (s hv)) ne)
      (fun i ↦ Set.disjoint_union_left.mpr ⟨free i, (Q.free i).mono_left s⟩)
  have pos : l ≠ 0 := fun e ↦ h.different sel L sl Q.loose.start e eq
  have back : r.y ∉ A := by
    intro hy
    exact pos (L.same (Q.loose.only _ hy hit).symm).2.2
  have sep : r.S ∩ T ⊆ {r.y} :=
    (Set.inter_subset_inter_right _ (t.trans Set.subset_union_right)).trans h.onlyHit
  let u : Track G w := ⟨_,_,_,_,_,r.trip.merge R sep⟩
  have loose : Loose D A p b u := by
    refine ⟨Set.union_subset h.sub (t.trans Q.loose.sub),h.start,?_,Q.loose.tip,?_⟩
    · intro x hx hmem
      rcases hmem with hr | ht
      · exact (h.only x hx hr).resolve_right (fun e ↦ back (e ▸ hx))
      have ex := Q.loose.only _ hx (t ht)
      subst x
      exact False.elim (pos (L.same (meet.subset ⟨L.left,ht⟩)).2.2)
    · change p r.x + (r.gain + e) = b.2
      rw [← add_assoc,eq,add_assoc,gain,Q.loose.value]
  refine ⟨⟨Q.P,u,loose,fun i ↦ Set.disjoint_union_left.mpr
    ⟨free i, (Q.free i).mono_left t⟩⟩,?_⟩
  exact Nat.add_lt_add_left (show r.bill + m < Q.t.bill by have := h.zero; omega) _

theorem cheaperMatch (h : Contact D A Q.used r) (sel : Selective G A p w)
    (i : Fin k) (hit : r.y ∈ (Q.P.path i).S) :
    ∃ U : Demo G w D A p k b, U.bill < Q.bill := by
  have inc (j) : (Q.P.path j).S ⊆ Q.used :=
    (Set.subset_iUnion (fun n ↦ (Q.P.path n).S) j).trans Set.subset_union_left
  obtain ⟨u,hu,s,lt⟩ := h.repair sel (Q.P.good i) (inc i) hit
  have sep (j) (ne : i ≠ j) : Disjoint u.S (Q.P.path j).S := by
    have e := Q.P.sep ne
    exact (Set.disjoint_union_left.mpr
      ⟨h.clean (inc j) (Set.disjoint_left.mp e hit),e⟩).mono_left s
  let P : Pack G w D A p k := {
    path := Function.update Q.P.path i u
    good := by
      intro j
      by_cases e : j = i
      · subst j
        simpa using hu
      simpa [Function.update_of_ne e] using Q.P.good j
    sep := by
      intro j l e
      by_cases h1 : j = i
      · subst j
        simpa [Function.update_of_ne e.symm] using sep l e
      by_cases h2 : l = i
      · subst l
        simpa [Function.update_of_ne e] using (sep j e.symm).symm
      simpa [Function.update_of_ne h1,Function.update_of_ne h2] using Q.P.sep e }
  have free : P.Free Q.t.S := by
    intro j
    by_cases e : j = i
    · subst j
      have clean := h.clean Set.subset_union_right (Set.disjoint_left.mp (Q.free i).symm hit)
      simpa [P] using (Set.disjoint_union_right.mpr ⟨clean.symm,Q.free i⟩).mono_right s
    simpa [P,Function.update_of_ne e] using Q.free j
  refine ⟨⟨P,Q.t,Q.loose,free⟩,Nat.add_lt_add_right ?_ _⟩
  show (∑ j, (P.path j).bill) < ∑ j, (Q.P.path j).bill
  apply Finset.sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j
      simpa [P] using lt.le
    simp [P,Function.update_of_ne e]
  · exact ⟨i,Finset.mem_univ _,by simpa [P] using lt⟩

theorem cheaper (h : Contact D A Q.used r) (sel : Selective G A p w)
    (max : MaximalPack G D A p k) :
    ∃ U : Demo G w D A p k b, U.bill < Q.bill := by
  rcases h.hit with hp | ht
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact Q.cheaperMatch h sel i hi
  exact Q.cheaperLoose h sel max ht

end Demo

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

import GeneralDeltaIP.AstraRegular.GDemo

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

theorem Trip.first {x y d S n} (h : Trip G w x y d S n) (zero : n = 0)
    {B : Set V} (hit : ¬ Disjoint S B) :
    ∃ z ∈ B, ∃ e T, Trip G w x z e T 0 ∧ T ⊆ S ∧ T ∩ B ⊆ {z} ∧ (y ∈ T → y = z) := by
  induction h with
  | nil x =>
    exact ⟨x,by simpa using hit,0,{x},.nil _,Set.Subset.rfl,Set.inter_subset_left,fun _ ↦ rfl⟩
  | @step x u y a d S n adj away tail ih =>
    by_cases hx : x ∈ B
    · exact ⟨x,hx,0,{x},.nil _,Set.singleton_subset_iff.mpr (Set.mem_insert _ _),
        Set.inter_subset_left,fun h ↦ h⟩
    have hit' : ¬ Disjoint S B := fun e ↦ hit (Set.disjoint_insert_left.mpr ⟨hx,e⟩)
    obtain ⟨hw,hn⟩ := Nat.add_eq_zero_iff.mp zero
    obtain ⟨z,hz,e,T,q,s,meet,last⟩ := ih hn hit'
    refine ⟨z,hz,a+e,insert x T,?_,Set.insert_subset_insert s,?_,?_⟩
    · simpa [hw] using Trip.step adj (fun e ↦ away (s e)) q
    · intro v hv
      exact meet ⟨hv.1.resolve_left (fun e ↦ hx (e ▸ hv.2)),hv.2⟩
    · intro h
      exact last (h.resolve_left (fun e ↦ away (e ▸ tail.right)))

theorem Exposed.least (hb : Exposed G D A p k b) (w : Cost Γ V) :
    ∃ Q : Demo G w D A p k b, ∀ U : Demo G w D A p k b, Q.bill ≤ U.bill := by
  obtain ⟨P,t,ht,ft⟩ := hb
  let Q : Demo G w D A p k b := ⟨P.recost w,t.recost w,ht.recost w,ft⟩
  have ex : ∃ n, ∃ U : Demo G w D A p k b, U.bill = n := ⟨_,Q,rfl⟩
  obtain ⟨U,h⟩ := Nat.find_spec ex
  exact ⟨U,fun R ↦ by rw [h]; exact Nat.find_min' ex ⟨R,rfl⟩⟩

namespace Demo

variable (Q : Demo G w D A p k b) (opt : ∀ U : Demo G w D A p k b, Q.bill ≤ U.bill)
  (sel : Selective G A p w) (max : MaximalPack G D A p k)

include opt sel max in
theorem avoid {x y d S} (q : Trip G w x y d S 0) (hx : x ∈ A)
    (only : ∀ u ∈ A, u ∈ S → u = x ∨ u = y) (s : S ⊆ D) (o : x ∉ Q.used) :
    Disjoint S Q.used := by
  by_contra hit
  obtain ⟨z,hz,e,T,r,sub,meet,last⟩ := q.first rfl hit
  have h : Contact D A Q.used ⟨_,_,_,_,_,r⟩ := by
    refine ⟨⟨sub.trans s,hx,?_⟩,rfl,o,hz,meet⟩
    intro u hu ht
    rcases only u hu (sub ht) with e|e
    · exact .inl e
    · subst u
      exact .inr (last ht)
  obtain ⟨U,lt⟩ := Q.cheaper h sel max
  exact (opt U).not_gt lt

variable {t : Track G 0}

include opt sel max in
theorem cover (h : Matched D A p t) (q : Trip G w t.x t.y t.gain t.S 0) :
    ∀ x ∈ t.S, x ∈ A → x ∈ Q.used := by
  intro x hx ha
  by_contra o
  have dis : Disjoint t.S Q.used := by
    rcases h.only _ ha hx with e|e
    · subst x
      exact Q.avoid opt sel max q h.start h.only h.sub o
    · subst x
      exact Q.avoid opt sel max (q.reverse sel.sym) h.finish
        (fun u hu hv ↦ (h.only _ hu hv).symm) h.sub o
  exact max.full Q.P (h.recost w)
    ((Q.P.free_iff _).mpr (dis.mono_right Set.subset_union_left))

include opt sel max in
theorem transfer (h : Loose D A p a t) (q : Trip G w t.x t.y t.gain t.S 0)
    (o : t.x ∉ Q.used) : Joint G D A p k a b := by
  have dis := Q.avoid opt sel max q h.start (fun u hu hv ↦ .inl (h.only _ hu hv)) h.sub o
  exact ⟨Q.P.recost 0,t,Q.t.recost 0,h,(Q.P.free_iff _).mpr
    (dis.mono_right Set.subset_union_left),Q.loose.recost 0,Q.free,
    dis.mono_right Set.subset_union_right⟩

end Demo

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

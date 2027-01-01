import GeneralDeltaIP.AstraRegular.GFirst

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

theorem Joint.exchange [Finite V] (max : MaximalPack G D A p k)
    (h : Joint G D A p k a c) (hb : Exposed G D A p k b) :
    Joint G D A p k a b ∨ Joint G D A p k b c := by
  obtain ⟨P,t,u,ht,ft,hu,fu,dis⟩ := h
  let T : Fin k ⊕ Bool → Track G 0 := Sum.elim P.path (fun i ↦ if i then u else t)
  have sep : Pairwise fun i j ↦ Disjoint (T i).S (T j).S := by
    rintro (i|i) (j|j) h
    · exact P.sep (fun e ↦ h (e ▸ rfl))
    · cases j
      · exact (ft i).symm
      · exact (fu i).symm
    · cases i
      · exact ft j
      · exact fu j
    · cases i <;> cases j
      · exact False.elim (h rfl)
      · exact dis
      · exact dis.symm
      · exact False.elim (h rfl)
  have marked (i) : Marked D A (T i) := by
    rcases i with i | i
    · exact (P.good i).toMarked
    cases i
    · exact ⟨ht.sub,ht.start,fun x hx h ↦ .inl (ht.only x hx h)⟩
    · exact ⟨hu.sub,hu.start,fun x hx h ↦ .inl (hu.only x hx h)⟩
  have diff (i) : (T i).y ∈ A → (T i).x ≠ (T i).y → p (T i).x + (T i).gain ≠ p (T i).y := by
    rcases i with i | i
    · exact fun _ _ ↦ (P.good i).diff
    cases i
    · exact fun hy e ↦ False.elim (e (ht.only _ hy t.trip.right).symm)
    · exact fun hy e ↦ False.elim (e (hu.only _ hy u.trip.right).symm)
  obtain ⟨v,sel,zero⟩ := chooseCost T sep marked diff
  obtain ⟨Q,opt⟩ := hb.least v
  by_cases ot : t.x ∈ Q.used
  · by_cases ou : u.x ∈ Q.used
    · have sub : insert t.x (insert u.x (P.used ∩ A)) ⊆ Q.used ∩ A := by
        refine Set.insert_subset ⟨ot,ht.start⟩ (Set.insert_subset ⟨ou,hu.start⟩ ?_)
        rintro x ⟨h,hx⟩
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
        exact ⟨Q.cover opt sel max (P.good i) (zero (.inl i)) x hi hx,hx⟩
      have out : t.x ∉ insert u.x (P.used ∩ A) := by
        rintro (e|h)
        · exact Set.disjoint_left.mp dis t.trip.left (e.symm ▸ u.trip.left)
        exact Set.disjoint_left.mp ((P.free_iff _).mp ft) t.trip.left h.1
      have out' : u.x ∉ P.used ∩ A := fun h ↦
        Set.disjoint_left.mp ((P.free_iff _).mp fu) u.trip.left h.1
      have le := Set.ncard_le_ncard sub
      rw [Set.ncard_insert_of_notMem out,Set.ncard_insert_of_notMem out',P.card,Q.card] at le
      omega
    exact .inr (Q.transfer opt sel max hu (zero (.inr true)) ou).symm
  exact .inl (Q.transfer opt sel max ht (zero (.inr false)) ot)

theorem Joint.edge (max : MaximalPack G D A p k)
    (h : Joint G D A p k a b) {d} (adj : G.adj a.1 b.1 d) : a.2 + d = b.2 := by
  obtain ⟨P,t,u,ht,ft,hu,fu,dis⟩ := h
  rw [← ht.tip, ← hu.tip] at adj
  have rev := u.trip.path.reverse (fun _ _ _ ↦ rfl)
  have q := Trip.step adj (Set.disjoint_left.mp dis t.trip.right) rev
  have sub : t.S ∩ insert t.y u.S ⊆ {t.y} := by
    intro v hv
    exact hv.2.resolve_right (Set.disjoint_left.mp dis hv.1)
  have trip := t.trip.path.merge q sub
  let r : Track G 0 := ⟨_,_,_,_,_,trip⟩
  have eq : r.S = t.S ∪ u.S := by
    change t.S ∪ insert t.y u.S = _
    rw [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left _ t.trip.right)]
  by_contra ne
  have matchr : Matched D A p r := by
    refine ⟨⟨eq.symm ▸ Set.union_subset ht.sub hu.sub,ht.start,?_⟩,hu.start,?_⟩
    · intro v hv hs
      rw [eq] at hs
      exact hs.imp (ht.only _ hv) (hu.only _ hv)
    · change p t.x + (t.gain + (d + -u.gain)) ≠ p u.x
      rw [← add_assoc,← add_assoc,ht.value,← sub_eq_add_neg,ne_eq,sub_eq_iff_eq_add,hu.value]
      exact ne
  apply max.full P matchr
  rw [eq]
  exact fun i ↦ Set.disjoint_union_left.mpr ⟨ft i,fu i⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

import GeneralDeltaIP.AstraWalks.Pairing

/-! # Gathering a heavy set of contacts on one reference cycle -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GainGraphs GroupConstrainedIP roundingCycles_aux_Rounding
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G}

structure Supply (C : Fin t → SimpleCycle D) (w : Fin t → ℝ) (d : Fin e → ℝ) (a : ℝ) : Prop where
  non : 0 ≤ d
  pos : 0 < a
  gain : ∀ i, (C i).gain ≠ 0
  cheap : ∀ i, ((C i).arcs.map d).sum < a
  mass : ∀ i, 0 < w i
  load : ∀ v, (∑ i with v ∈ (C i).verts, w i) ≤ 1

def Separate (C : Fin t → SimpleCycle D) (A B : Finset (Fin t)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, Disjoint (C i).verts (C j).verts

def Linked (C : Fin t → SimpleCycle D) (w : Fin t → ℝ) (U : Finset (Fin t)) (p : ℝ) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, p ≤ ∑ i ∈ A, w i → p ≤ ∑ i ∈ B, w i → ¬ Separate C A B

structure Contacts (C : Fin t → SimpleCycle D) (U : Finset (Fin t)) where
  R : SimpleCycle D
  mem : R ∈ Set.range C
  S : Finset (Fin t)
  sub : S ⊆ U
  x : Fin t → Fin n
  touch : ∀ i ∈ S, x i ∈ (C i).verts
  onRef : ∀ i ∈ S, x i ∈ R.verts

variable {C : Fin t → SimpleCycle D} {w : Fin t → ℝ}
  {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)} {s : ℕ}

omit [AddCommGroup G] in
theorem vertex (Q : SimpleCycle D) : Q.verts.Nonempty := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ Q.nonempty
  have aux {V : Type} (l : List V) (v : V) (h : v ∈ l) : l.toFinset.Nonempty :=
    ⟨v,List.mem_toFinset.mpr h⟩
  exact aux _ (D.tail j) (List.mem_map_of_mem hj)

omit [AddCommGroup G] in
theorem Separate.disjoint {A B} (h : Separate C A B) : Disjoint A B := by
  refine disjoint_left.mpr fun i hi hj ↦ ?_
  obtain ⟨v,hv⟩ := vertex (C i)
  exact disjoint_left.mp (h i hi i hj) hv hv

omit [AddCommGroup G] in
theorem combineMany {A B} (ha : A ⊆ U) (hb : B ⊆ U) (sep : Separate C A B)
    (a : Many C A (s+1)) (b : Many C B (s+1)) : Many C U (s+2) := by
  obtain ⟨L,la,lc,ld⟩ := a
  obtain ⟨R,rb,rc,rd⟩ := b
  refine ⟨L ∪ R,union_subset (la.trans ha) (rb.trans hb),?_,?_⟩
  · rw [card_union_of_disjoint (sep.disjoint.mono la rb)]
    omega
  intro i hi j hj ne
  rcases mem_union.mp hi with l|l <;> rcases mem_union.mp hj with r|r
  · exact ld l r ne
  · exact sep i (la l) j (rb r)
  · exact (sep j (la r) i (rb l)).symm
  exact rd l r ne

omit [AddCommGroup G] in
theorem heavy (C : Fin t → SimpleCycle D) (w : Fin t → ℝ)
    (K : ℝ) (s : ℕ) (U : Finset (Fin t)) (big : s*K < ∑ i ∈ U, w i) (nn : 0 ≤ K) :
    Many C U (s+1) ∨ ∃ H : Contacts C U, K < ∑ i ∈ H.S, w i := by
  have nonempty : U.Nonempty := by
    by_contra! emp
    simp [emp] at big
    exact big.not_ge (mul_nonneg (Nat.cast_nonneg _) nn)
  induction s generalizing U with
  | zero =>
    obtain ⟨r,hr⟩ := nonempty
    exact .inl ⟨{r},singleton_subset_iff.mpr hr,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨r,hr⟩ := nonempty
    let S := U.filter fun i ↦ ¬Disjoint (C i).verts (C r).verts
    have su : S ⊆ U := filter_subset _ _
    have rs : r ∈ S := mem_filter.mpr ⟨hr,fun dis ↦
      (vertex (C r)).ne_empty (disjoint_self.mp dis)⟩
    by_cases h : K < ∑ i ∈ S, w i
    · have touch (i : Fin t) : ∃ x : Fin n, i ∈ S → x ∈ (C i).verts ∧ x ∈ (C r).verts := by
        by_cases mem : i ∈ S
        · obtain ⟨v,hv⟩ := not_disjoint_iff.mp (mem_filter.mp mem).2
          exact ⟨v,fun _ ↦ hv⟩
        exact ⟨(C r).start,fun a ↦ (mem a).elim⟩
      choose x hx using touch
      exact .inr ⟨⟨C r,⟨r,rfl⟩,S,su,x,fun i hi ↦ (hx i hi).1,fun i hi ↦ (hx i hi).2⟩,h⟩
    have rest : s*K < ∑ i ∈ U \ S, w i := by
      rw [sum_sdiff_eq_sub su]
      push_cast at big
      linarith
    have ne : (U \ S).Nonempty := by
      by_contra! emp
      simp [emp] at rest
      exact rest.not_ge (mul_nonneg (Nat.cast_nonneg _) nn)
    rcases ih _ rest ne with ⟨A,sub,size,pair⟩|⟨H,bound⟩
    · have avoid (i) (hi : i ∈ A) : Disjoint (C i).verts (C r).verts := by
        obtain ⟨a,b⟩ := mem_sdiff.mp (sub hi)
        exact not_not.mp fun no ↦ b (mem_filter.mpr ⟨a,no⟩)
      have ra : r ∉ A := fun a ↦ (mem_sdiff.mp (sub a)).2 rs
      refine .inl ⟨insert r A,insert_subset hr (sub.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem ra]; omega
      intro i hi j hj neq
      by_cases ir : i = r
      · subst i
        exact (avoid j ((mem_insert.mp hj).resolve_left (Ne.symm neq))).symm
      have ai := (mem_insert.mp hi).resolve_left ir
      by_cases jr : j = r
      · subst j
        exact avoid i ai
      exact pair ai ((mem_insert.mp hj).resolve_left jr) neq
    exact .inr ⟨⟨H.R,H.mem,H.S,H.sub.trans sdiff_subset,H.x,H.touch,H.onRef⟩,bound⟩

theorem Supply.mass_le (h : Supply C w d a) (i : Fin t) : w i ≤ 1 := by
  obtain ⟨v,hv⟩ := vertex (C i)
  exact (single_le_sum (f := w) (fun j _ ↦ (h.mass j).le)
    (mem_filter.mpr ⟨mem_univ _,hv⟩)).trans (h.load v)

end GroupOptimization.GeneralDeltaIP.AstraWalks

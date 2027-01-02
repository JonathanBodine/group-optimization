import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.MarkingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {shape : Shape} {r w : ℕ}
  {p : Parameters G} {F : Grid Ξ shape r w} {Z : Zone p r shape}

private theorem marking_aux_nail {v : V} (h : InnerNail F Z v) :
    ∃ a ∈ markingAtoms F Z, a.vertices = {v} := by
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨⟨u, u, {v}⟩, ⟨⟨Set.singleton_nonempty _, .inl ⟨u, ?_⟩⟩, hu, hu⟩, rfl⟩
  rcases hv with rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)

open Finset

private theorem marking_aux_choose (L : WalkFamily F Z) (Q : Walk (cover H) → Prop)
    (rule : Rule L Q) (A : Finset (Atom V r w)) (used : Finset (Fin L.size))
    (room : A.card * (2 * Fintype.card G) + used.card < L.size) :
    ∃ i ∉ used, ∃ η, Piece (markingAtoms F Z) (L.walk i) η ∧ Q η ∧
      ∃ B : Finset (Atom V r w), B.card ≤ 2 ∧ ↑B ⊆ markingAtoms F Z ∧
        (∀ a ∈ F.atoms, EndAtom η a → a ∈ B ∧ a ∉ A) ∧
        ∀ x ∈ η.verts, ∀ a ∈ markingAtoms F Z, x.1 ∈ a.vertices → a ∈ A ∪ B := by
  let f (a : Atom V r w) := if h : a.vertices.Nonempty then h.choose else (L.walk
    ⟨0, by omega⟩).start.1
  let bad := univ.filter fun i ↦ ¬ Survives (L.walk i) (A.image f)
  have bound : (bad ∪ used).card < (univ : Finset (Fin L.size)).card := by
    rw [card_univ, Fintype.card_fin]
    exact (card_union_le _ _).trans_lt (lt_of_le_of_lt (Nat.add_le_add_right
      ((marking_aux_hits L _).trans (Nat.mul_le_mul_right _ card_image_le)) _) room)
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok : Survives (L.walk i) (A.image f) :=
    Classical.byContradiction fun h ↦ hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  let W := L.walk i
  let P (k : ℕ) := ∃ x, W.verts[k]? = some x ∧
    ∃ a ∈ markingAtoms F Z, x.1 ∈ a.vertices ∧ a ∉ A
  let S := (range W.verts.length).filter P
  have mem (k) : k ∈ S ↔ P k := by
    rw [mem_filter, mem_range]
    refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
    revert h
    rintro ⟨x, hx, _⟩
    exact List.getElem?_eq_some_iff.mp hx |>.choose
  have splitAt {k : ℕ} {x : State V} (hk : W.verts[k]? = some x)
      (hn : InnerNail F Z x.1) : k ∈ S := by
    obtain ⟨a, ha, he⟩ := marking_aux_nail hn
    refine (mem k).mpr ⟨x, hk, a, ha, by rw [he]; exact Set.mem_singleton _, fun h ↦
      ok _ (List.mem_of_getElem? hk) (mem_image.mpr ⟨a, h, ?_⟩)⟩
    have hh : a.vertices.Nonempty := by rw [he]; exact Set.singleton_nonempty _
    unfold f
    rw [dite_eq_left hh]
    have ht := hh.choose_spec
    exact (show ∀ y ∈ a.vertices, y = x.1 by rw [he]; simp) _ ht
  obtain ⟨k, hk, l, hl, consecutive, η, seg, prop⟩ := rule i S
    (splitAt (k := 0) (x := W.start) rfl (L.start i))
    (splitAt (marking_aux_last W.follows) (L.finish i)) (by
      intro n hn
      obtain ⟨x, hx, a, ha, hv, _⟩ := (mem _).mp hn
      exact ⟨x, hx, a, ha, hv⟩)
  obtain ⟨x, hx, a, ha, hv, na⟩ := (mem _).mp hk
  obtain ⟨y, hy, b, hb, hw, nb⟩ := (mem _).mp hl
  have hx' : x = η.start := Option.some.inj (hx.symm.trans seg.2.1)
  subst x
  have hy' : y = η.finish := Option.some.inj (hy.symm.trans seg.2.2.1)
  subst y
  refine ⟨i, fun h ↦ hi (mem_union_right _ h), η,
    ⟨k, l, ⟨_, hx, a, ha, hv⟩, ⟨_, hy, b, hb, hw⟩, seg⟩, prop, {a, b},
    (card_insert_le _ _).trans (by simp), ?_, ?_, ?_⟩
  · intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact ha
    · exact mem_singleton.mp hc ▸ hb
  · intro c hc endpt
    rcases endpt with h | h
    · rw [marking_aux_partition hc ha.1 h hv]
      exact ⟨by simp, na⟩
    · rw [marking_aux_partition hc hb.1 h hw]
      exact ⟨by simp, nb⟩
  intro z hz c hc hzc
  by_cases h : c ∈ A
  · exact mem_union_left _ h
  obtain ⟨n, lo, up, hn⟩ := marking_aux_segment seg hz
  have ns := (mem n).mpr ⟨z, hn, c, hc, hzc, h⟩
  have := consecutive n ns
  rcases (show n = k ∨ n = l by omega) with rfl | rfl
  · obtain rfl := Option.some.inj (hn.symm.trans hx)
    rw [marking_aux_partition hc.1 ha.1 hzc hv]
    simp
  · obtain rfl := Option.some.inj (hn.symm.trans hy)
    rw [marking_aux_partition hc.1 hb.1 hzc hw]
    simp

variable {t : ℕ}

/-- Induct on the number of occupied slots. Each new piece avoids every marked
atom, so filling one slot preserves uniqueness at both ends. -/
private theorem marking_aux_partial (L : Fin t → WalkFamily F Z)
    (Q : Fin t → Walk (cover H) → Prop) (rule : ∀ u, Rule (L u) (Q u))
    (room : ∀ u, 2 * (t * p.M) * (2 * Fintype.card G) + p.M < (L u).size)
    (S : Finset (Fin t × Fin p.M)) :
    ∃ (A : Finset (Atom V r w)) (f : (q : Fin t × Fin p.M) → Fin (L q.1).size)
      (η : Fin t × Fin p.M → Walk (cover H)),
      ↑A ⊆ markingAtoms F Z ∧ A.card ≤ 2 * S.card ∧
      (∀ u k l, (u,k) ∈ S → (u,l) ∈ S → f (u,k) = f (u,l) → k = l) ∧
      (∀ q ∈ S, Piece (markingAtoms F Z) ((L q.1).walk (f q)) (η q) ∧
        Q q.1 (η q) ∧ (∀ a ∈ F.atoms, EndAtom (η q) a → a ∈ A) ∧
        ∀ x ∈ (η q).verts, ∀ a ∈ markingAtoms F Z, x.1 ∈ a.vertices → a ∈ A) ∧
      ∀ q ∈ S, ∀ z ∈ S, ∀ a ∈ F.atoms, EndAtom (η q) a → EndAtom (η z) a → q = z := by
  induction S using Finset.induction_on with
  | empty =>
    let f (q : Fin t × Fin p.M) : Fin (L q.1).size := ⟨0, by have := room q.1; omega⟩
    exact ⟨∅, f, fun q ↦ (L q.1).walk (f q), by simp⟩
  | @insert q S hq ih =>
    obtain ⟨A, f, η, elig, bd, inj, pieces, uniq⟩ := ih
    let used : Finset (Fin (L q.1).size) := univ.image fun k : Fin p.M ↦ f (q.1,k)
    have small : used.card ≤ p.M := card_image_le.trans (by simp)
    have sz : S.card ≤ t * p.M := by simpa using card_le_univ S
    obtain ⟨i, fresh, W, piece, prop, B, b, e, ends, cov⟩ :=
      marking_aux_choose (L q.1) (Q q.1) (rule _) A used
        (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _
          (bd.trans (Nat.mul_le_mul_left _ sz))) small) (room _))
    refine ⟨A ∪ B, Function.update f q i, Function.update η q W, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast Set.union_subset elig e
    · rw [card_insert_of_notMem hq]
      exact (card_union_le _ _).trans (by omega)
    · intro u k l hki hli eq
      have old : ∀ z ∈ S, z ≠ q := by rintro _ hz rfl; exact hq hz
      rcases mem_insert.mp hki with he | hk <;> rcases mem_insert.mp hli with he' | hl
      · exact congrArg Prod.snd (he.trans he'.symm)
      · subst q
        rw [Function.update_self, Function.update_of_ne (old _ hl)] at eq
        exact (fresh (mem_image.mpr ⟨l, mem_univ _, eq.symm⟩)).elim
      · subst q
        rw [Function.update_of_ne (old _ hk), Function.update_self] at eq
        exact (fresh (mem_image.mpr ⟨k, mem_univ _, eq⟩)).elim
      · rw [Function.update_of_ne (old _ hk), Function.update_of_ne (old _ hl)] at eq
        exact inj _ _ _ hk hl eq
    · intro z hzi
      rcases mem_insert.mp hzi with rfl | hz
      · rw [Function.update_self, Function.update_self]
        exact ⟨piece, prop, fun a ha h ↦ mem_union_right _ (ends a ha h).1, cov⟩
      · have ne : z ≠ q := by rintro rfl; exact hq hz
        rw [Function.update_of_ne ne, Function.update_of_ne ne]
        obtain ⟨h, k, l, m⟩ := pieces z hz
        exact ⟨h, k, fun a ha h ↦ mem_union_left _ (l a ha h),
          fun x hx a ha h ↦ mem_union_left _ (m x hx a ha h)⟩
    · intro z hzi y hyi a ha az ay
      have old (z) (hz : z ∈ S) (h : EndAtom (Function.update η q W z) a) : a ∈ A := by
        rw [Function.update_of_ne (show z ≠ q by rintro rfl; exact hq hz)] at h
        exact (pieces z hz).2.2.1 a ha h
      rcases mem_insert.mp hzi with rfl | hz <;> rcases mem_insert.mp hyi with rfl | hy
      · rfl
      · rw [Function.update_self] at az
        exact ((ends a ha az).2 (old _ hy ay)).elim
      · rw [Function.update_self] at ay
        exact ((ends a ha ay).2 (old _ hz az)).elim
      · rw [Function.update_of_ne (show z ≠ q by rintro rfl; exact hq hz)] at az
        rw [Function.update_of_ne (show y ≠ q by rintro rfl; exact hq hy)] at ay
        exact uniq z hz y hy a ha az ay

end

/-- Lemma J.3 (Marking). For t ≤ T families with at least P members and a rule each, mark
at most 2tM marking atoms. Select M pieces satisfying the rule from distinct indexed members
of each family, allowing repeated walks. Every marking atom visited by a piece is marked,
and no atom is an end atom of two pieces. -/
theorem marking (p : Parameters G) (H : SignedGraph V E) (hH : Loopless H) (Ξ : OneState H)
    {shape : Shape} {r w : ℕ} (F : Grid Ξ shape r w) (Z : Zone p r shape)
    (t : ℕ) (ht : t ≤ p.T) (L : Fin t → WalkFamily F Z) (𝒬 : Fin t → Walk (cover H) → Prop)
    (hrule : ∀ u, Rule (L u) (𝒬 u)) (hsize : ∀ u, p.P ≤ (L u).size) :
    Nonempty (Marking L 𝒬) := by
  have room (u) : 2 * (t * p.M) * (2 * Fintype.card G) + p.M < (L u).size := by
    apply lt_of_lt_of_le _ (hsize u)
    unfold Parameters.P
    have hg := p.size
    have hh := Nat.mul_le_mul_right (p.M * Fintype.card G) ht
    have hm := Nat.mul_le_mul_right p.M hg
    nlinarith [Nat.zero_le (p.T * (p.M * Fintype.card G)), Nat.zero_le (p.T * Fintype.card G)]
  obtain ⟨A, f, η, elig, bd, inj, pieces, uniq⟩ :=
    marking_aux_partial L 𝒬 hrule room Finset.univ
  refine ⟨⟨A, elig, by simpa [mul_assoc] using bd,
    fun u ↦ ⟨fun k ↦ f (u,k), fun {k l} ↦ inj u k l (Finset.mem_univ _) (Finset.mem_univ _)⟩,
    fun u k ↦ η (u,k), fun u k ↦ (pieces (u,k) (Finset.mem_univ _)).1,
    fun u k ↦ (pieces (u,k) (Finset.mem_univ _)).2.1,
    fun u k ↦ (pieces (u,k) (Finset.mem_univ _)).2.2.2, ?_⟩⟩
  intro u k v l a ha h k'
  exact Prod.mk.inj (uniq (u,k) (Finset.mem_univ _) (v,l) (Finset.mem_univ _) a ha h k')

end GroupOptimization.DeltaModularIP
end

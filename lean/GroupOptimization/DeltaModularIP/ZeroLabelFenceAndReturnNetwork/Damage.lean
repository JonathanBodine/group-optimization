import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.DamageHelpers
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

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {shape : Shape} {r w : ℕ}
  {p : Parameters G} {F : Grid Ξ shape r w} {Z : Zone p r shape}

private theorem damage_aux_dirty (F : Grid Ξ shape r w) (X : Finset V)
    {I : Type} (c : Cell r w → I) : (dirty F X c).ncard ≤ 2 * X.card := by
  let S (v : V) := {a ∈ F.atoms | v ∈ a.vertices}
  let D (v : V) : Finset I :=
    if h : (S v).Nonempty then {c h.choose.src, c h.choose.dst} else ∅
  have cover : dirty F X c ⊆ (↑(X.biUnion D) : Set I) := by
    rintro i ⟨a, ha, ⟨v, hv, hx⟩, hi⟩
    refine mem_biUnion.mpr ⟨v, hx, ?_⟩
    have h : (S v).Nonempty := ⟨a, ha, hv⟩
    have eq := marking_aux_partition h.choose_spec.1 ha h.choose_spec.2 hv
    unfold D
    rw [dite_eq_left h, eq]
    simpa [incident] using hi
  apply (Set.ncard_le_ncard cover).trans
  rw [Set.ncard_coe_finset, mul_comm]
  apply card_biUnion_le_card_mul
  intro v _
  unfold D
  split
  · exact (card_insert_le _ _).trans (by simp)
  · simp

private theorem damage_aux_ball (j : Fin r) :
    #{i : Fin r | horizontalDistance .wall i j ≤ 3} ≤ 7 := by
  by_cases h : r ≤ 7
  · exact (card_le_univ _).trans (by simpa)
  let code (i : Fin r) :=
    if i.val + 3 < j.val then i.val + r + 3 - j.val
    else if j.val + 3 < i.val then i.val + 3 - (j.val + r)
    else i.val + 3 - j.val
  apply le_trans (b := (range 7).card) _ (by simp)
  apply card_le_card_of_injOn code
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    simp only [horizontalDistance, ↓reduceIte, Nat.dist] at hi'
    rw [mem_coe, mem_range]
    unfold code
    split_ifs <;> omega
  · intro i hi k hk eq
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    simp only [horizontalDistance, ↓reduceIte, Nat.dist] at hi' hk'
    apply Fin.ext
    unfold code at eq
    split_ifs at eq <;> omega

private theorem damage_aux_near (D : Set (Fin r)) :
    ∃ B : Finset (Fin r), B.card ≤ D.ncard * 7 ∧
      ∀ i j, j ∈ D → horizontalDistance .wall i j ≤ 3 → i ∈ B := by
  let ball (j : Fin r) := univ.filter fun i ↦ horizontalDistance .wall i j ≤ 3
  refine ⟨D.toFinset.biUnion ball, ?_, fun i j hj h ↦
    mem_biUnion.mpr ⟨j, Set.mem_toFinset.mpr hj, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  rw [Set.ncard_eq_toFinset_card']
  exact card_biUnion_le_card_mul _ _ _ fun j _ ↦ damage_aux_ball j

private theorem damage_aux_five (F : Grid Ξ shape r w) (u : Cell r w) :
    ∃ D : Finset (Atom V r w), D.card ≤ 5 ∧ ∀ a ∈ F.atoms, a.src = u → a ∈ D := by
  let gap (d : Gap shape r w) : Atom V r w := ⟨d.src, d.dst, Prod.fst '' interior (F.gap d)⟩
  let a : Atom V r w := ⟨u, u, {(F.ξ u).start.1}⟩
  have one (R : Cell r w → Cell r w → Prop)
      (hR : ∀ x y, R u x → R u y → x = y) :
      ∃ b, ∀ d : Gap shape r w, d.src = u → R d.src d.dst → gap d = b := by
    by_cases h : ∃ d : Gap shape r w, d.src = u ∧ R d.src d.dst
    · obtain ⟨⟨s,t,h₁⟩, hs, ht⟩ := h
      change s = u at hs
      subst s
      refine ⟨gap ⟨u,t,h₁⟩, ?_⟩
      rintro ⟨z,v,h₂⟩ hz hv
      change z = u at hz
      subst z
      obtain rfl := hR v t hv ht
      rfl
    · exact ⟨a, fun d hd hr ↦ (h ⟨d, hd, hr⟩).elim⟩
  obtain ⟨b,hb⟩ := one Across (by
    intro x y hx hy
    refine Prod.ext (hx.1.symm.trans hy.1) (Fin.ext ?_)
    have h := hx.2
    have g := hy.2
    split at h <;> split at g <;> omega)
  obtain ⟨c,hc⟩ := one (Down shape) (by
    intro x y hx hy
    refine Prod.ext (Fin.ext ?_) (hx.1.symm.trans hy.1)
    rcases hx.2 with h | ⟨_,h,k⟩ <;> rcases hy.2 with h' | ⟨_,h',k'⟩ <;> omega)
  refine ⟨{a, ⟨u,u,{(F.ξ u).finish.1}⟩, ⟨u,u,Prod.fst '' interior (F.ξ u)⟩, b, c},
    ?_, ?_⟩
  · iterate 4
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
    simp
  · intro z hz he
    rcases hz.2 with ⟨v, rfl | rfl | rfl⟩ | ⟨d, rfl⟩
    · change v = u at he
      subst v
      exact mem_insert_self _ _
    · change v = u at he
      subst v
      exact mem_insert_of_mem (mem_insert_self _ _)
    · change v = u at he
      subst v
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · change gap d ∈ _
      rcases d.follows with h | h
      · rw [hb d he h]; simp
      · rw [hc d he h]; simp

private theorem damage_aux_spoiled (F : Grid Ξ shape r w) (X : Finset V) :
    ∃ D : Finset (Atom V r w), D.card ≤ 5 * (14 * X.card) ^ 2 ∧
      ∀ a ∈ F.atoms, Spoiled F X a → a ∈ D := by
  obtain ⟨I,hi,ci⟩ := damage_aux_near (dirty F X Prod.fst)
  obtain ⟨J,hj,cj⟩ := damage_aux_near (dirty F X Prod.snd)
  have bi := damage_aux_dirty F X Prod.fst
  have bj := damage_aux_dirty F X Prod.snd
  choose S bd ok using damage_aux_five F
  refine ⟨(I ×ˢ J).biUnion S, ?_, ?_⟩
  · apply (card_biUnion_le_card_mul _ _ 5 fun u _ ↦ bd u).trans
    rw [card_product, mul_comm _ 5, sq]
    exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul (by omega) (by omega))
  · rintro a ha ⟨⟨i, di, ei⟩, ⟨j, dj, ej⟩⟩
    refine mem_biUnion.mpr ⟨a.src, mem_product.mpr ⟨ci _ i di ?_, cj _ j dj ?_⟩, ok _ a ha rfl⟩
    · simp only [horizontalDistance, ↓reduceIte] at ei ⊢
      split at ei
      · simpa using ei
      · exact min_le_of_left_le ei
    · simp only [horizontalDistance, ↓reduceIte]
      exact min_le_of_left_le ej

end

/-- Lemma J.4 (Damage). For a marking as in Lemma J.3 and at most m deleted
vertices, bound the dirty indices and spoiled atoms. Clean indices protect
their atoms and lines. Each family retains a surviving piece with unspoiled ends. -/
theorem damage (p : Parameters G) (H : SignedGraph V E) (hH : Loopless H) (Ξ : OneState H)
    {shape : Shape} {r w : ℕ} (F : Grid Ξ shape r w) (Z : Zone p r shape)
    (t : ℕ) (ht : t ≤ p.T) (L : Fin t → WalkFamily F Z) (𝒬 : Fin t → Walk (cover H) → Prop)
    (hrule : ∀ u, Rule (L u) (𝒬 u)) (hsize : ∀ u, p.P ≤ (L u).size)
    (A : Marking L 𝒬) (X : Finset V) (hX : X.card ≤ p.m) :
    (dirty F X Prod.fst).ncard ≤ 2 * X.card ∧
    (dirty F X Prod.snd).ncard ≤ 2 * X.card ∧
    {a ∈ F.atoms | Spoiled F X a}.ncard ≤ 5 * (14 * X.card) ^ 2 ∧
    CleanLines F X Prod.fst ∧ CleanLines F X Prod.snd ∧
    ∀ u, ∃ k, Survives (A.η u k) X ∧
      ∀ a ∈ F.atoms, EndAtom (A.η u k) a → ¬ Spoiled F X a := by
  obtain ⟨D, bd, cover⟩ := damage_aux_spoiled F X
  refine ⟨damage_aux_dirty F X _, damage_aux_dirty F X _, ?_,
    damage_aux_clean F X _, damage_aux_clean F X _, ?_⟩
  · have sub : {a ∈ F.atoms | Spoiled F X a} ⊆ (↑D : Set _) :=
      fun a h ↦ cover a h.1 h.2
    exact (Set.ncard_le_ncard sub).trans (by simpa using bd)
  intro u
  let hit := Finset.univ.filter fun k ↦ ¬ Survives (A.η u k) X
  have hh : hit.card ≤ X.card * (2 * Fintype.card G) := by
    apply le_trans _ (marking_aux_hits (L u) X)
    refine Finset.card_le_card_of_injOn (A.pick u) ?_ (A.pick u).injective.injOn
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
      (Finset.mem_filter.mp hk).2 (fun x hx ↦ h x ?_)⟩
    obtain ⟨i,j,_,_,seg⟩ := A.piece u k
    obtain ⟨_,_,_,he⟩ := marking_aux_segment seg hx
    exact List.mem_of_getElem? he
  let ends (a : Atom V r w) :=
    Finset.univ.filter fun k ↦ a ∈ F.atoms ∧ EndAtom (A.η u k) a
  have he : (D.biUnion ends).card ≤ D.card * 1 := by
    apply Finset.card_biUnion_le_card_mul
    intro a _
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ha, hai⟩ := (Finset.mem_filter.mp hi).2
    exact (A.unique u i u j a ha hai (Finset.mem_filter.mp hj).2.2).2
  have room : X.card * (2 * Fintype.card G) + 5 * (14 * X.card) ^ 2 < p.M := by
    apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hX)
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 14 hX) 2)))
    unfold Parameters.M
    nlinarith [Nat.zero_le (Fintype.card G * p.m ^ 2), Nat.zero_le (Fintype.card G * p.m)]
  have sz : (hit ∪ D.biUnion ends).card < (Finset.univ : Finset (Fin p.M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  obtain ⟨k, _, good⟩ := Finset.exists_mem_notMem_of_card_lt_card sz
  refine ⟨k, Classical.byContradiction fun h ↦ good (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), ?_⟩
  exact fun a ha h s ↦ good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨a, cover a ha s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h⟩⟩))

end GroupOptimization.DeltaModularIP
end

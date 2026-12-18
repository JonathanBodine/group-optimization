module

public import GroupOptimization.WallBlocks.Timing

/-!
# Monotone cutoffs on inputs

Use the least cutoff covering more than r inputs. This asymmetric
quantile suffices as soon as W > 3r. The displayed choice of W in
the manuscript has this property. A single separation transmits the
cutoff across all intermediate clusters, even the exceptional ones.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks.Timing

open DirectedPaths RootedWall Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V}
    {W p r : ℕ} {P : Chain D W p} {R : Linkage D r} (T : Timing P R)

def many (i : Fin p) (b : ℤ) := r < ((P.cluster i).inputs.filter fun v ↦ T.d v ≤ b).card

theorem threshold (hw : 3*r < W) (i : Fin p) : ∃ t : ℤ, ∀ b, T.many i b ↔ t ≤ b := by
  let I := (P.cluster i).inputs
  have hi : I.card = W := (P.cluster i).left
  have ne : I.Nonempty := card_pos.mp (by omega)
  classical
  let A := I.filter fun x ↦ T.many i (T.d x)
  have hn : A.Nonempty := by
    obtain ⟨x,hx,hm⟩ := I.exists_max_image T.d ne
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    change r < (I.filter fun v ↦ T.d v ≤ T.d x).card
    rw [filter_true_of_mem hm]
    omega
  obtain ⟨x,hx,hm⟩ := A.exists_min_image T.d hn
  refine ⟨T.d x,fun b ↦ ⟨?_,?_⟩⟩
  · intro hb
    let S := I.filter fun y ↦ T.d y ≤ b
    obtain ⟨y,hy,hy'⟩ := S.exists_max_image T.d (card_pos.mp (Nat.zero_lt_of_lt hb))
    refine le_trans (hm y (mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩)) (mem_filter.mp hy).2
    exact lt_of_lt_of_le hb (card_le_card (fun v hv ↦
      mem_filter.mpr ⟨(mem_filter.mp hv).1,hy' v hv⟩))
  intro ht
  refine lt_of_lt_of_le (mem_filter.mp hx).2 (card_le_card ?_)
  exact fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans ht⟩

theorem divide [Fintype V] (b : ℤ) :
    ∃ A B : Finset V, DirectedSeparation P.graph A B ∧ (A ∩ B).card ≤ r ∧
      (∀ v, T.d v ≤ b → v ∈ A) ∧ (∀ v, b < T.d v → v ∈ B) := by
  let A := univ.filter fun v ↦ v ∈ T.X b ∨ T.d v ≤ b
  let B := univ.filter fun v ↦ v ∈ T.X b ∨ b < T.d v
  have ha v : v ∈ A ↔ v ∈ T.X b ∨ T.d v ≤ b := by simp [A]
  have hb v : v ∈ B ↔ v ∈ T.X b ∨ b < T.d v := by simp [B]
  refine ⟨A,B,⟨?_,?_⟩,?_,fun v h ↦ (ha v).mpr (.inr h),fun v h ↦ (hb v).mpr (.inr h)⟩
  · ext v
    simp only [mem_union,ha,hb,mem_univ,iff_true]
    omega
  · intro x hx y hy e
    rw [mem_sdiff,ha,hb] at hx
    rw [mem_sdiff,hb,ha] at hy
    have nx : x ∉ T.X b := fun h ↦ hx.2 (.inl h)
    have ny : y ∉ T.X b := fun h ↦ hy.2 (.inl h)
    exact hy.2 (.inr (T.edge e nx ny (hx.1.resolve_left nx)))
  have : A ∩ B = T.X b := by
    ext v
    rw [mem_inter,ha,hb]
    by_cases h : v ∈ T.X b <;> simp [h]
  rw [this]
  exact (T.cut b).1

theorem later [Fintype V] (hw : 3*r < W) {i j : Fin p} {b : ℤ}
    (h : i ≤ j) (hi : T.many i b) : T.many j b := by
  rcases h.eq_or_lt with rfl|ht
  · exact hi
  obtain ⟨A,B,sep,hx,ha,hb⟩ := T.divide b
  have h₁ : (A ∩ B).card < ((P.cluster i).inputs ∩ A).card := by
    refine lt_of_le_of_lt hx (lt_of_lt_of_le hi (card_le_card ?_))
    intro v hv
    exact mem_inter.mpr ⟨(mem_filter.mp hv).1,ha v (mem_filter.mp hv).2⟩
  have hm := transmit sep (by omega) ht h₁ (fun k _ _ _ _ e ↦ .inl ⟨k,e⟩)
    (fun k g _ _ _ _ e ↦ .inr ⟨k,g,e⟩)
  let I := (P.cluster j).inputs
  let L := I.filter (fun v ↦ T.d v ≤ b)
  have hs : I ⊆ L ∪ (I ∩ B) := by
    intro v hv
    by_cases h : T.d v ≤ b
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hv,hb v (not_le.mp h)⟩)
  have := (card_le_card hs).trans (card_union_le ..)
  have he : I.card = W := (P.cluster j).left
  change (I ∩ B).card ≤ _ at hm
  change r < L.card
  omega

end GroupOptimization.WallBridge.Blocks.Timing

module

public import GroupOptimization.WallSweep.Classes

/-!
# Using the same cuts in the opposite orientation

If the chosen cuts already cover all marks, discard all columns
qualifying in any interval, together with the columns meeting the
exceptional set at its upper end. Among the survivors, choose u columns
that agree on each row's interval. Many intervals must occur on these lines.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sweep

open Finset

variable {z n d h u r : ℕ}

/-- The columns supply lines. A transversal row will be clipped to the
interval of its marks on those lines. Every line avoids each cut used
to bound a hull from above. -/
theorem few (f : Fin z → Fin n → ℤ) (bad : ℤ → Finset (Fin n))
    (hs : ∀ t, (bad t).card ≤ r) (a b : Fin d → ℤ) (sep : Separated a b)
    (hu : 0 < u) (hd : 0 < d) (hz : u*h ≤ z) (size : d * (3*r+z) + d^z * u ≤ n)
    (small : ∀ k, (qualified f u (a k) (b k)).card ≤ 2*r+z)
    (cover : ∀ j i, ∃ k, a k < f i j ∧ f i j ≤ b k) :
    ∃ S : Strips (Function.swap f) u h, ∀ i j, S.line j ∉ bad (S.right i) := by
  let discard (k : Fin d) := qualified f u (a k) (b k) ∪ bad (b k)
  let U := univ.biUnion discard
  have hU : U.card ≤ d*(3*r+z) := by
    rw [← Fintype.card_fin d, ← card_univ]
    apply card_biUnion_le_card_mul
    intro i _
    exact (card_union_le ..).trans ((Nat.add_le_add (small i) (hs _)).trans (by omega))
  let A := univ \ U
  have enough : d^z * u ≤ A.card := by
    have hc : A.card + U.card = n := by
      unfold A
      rw [card_sdiff_add_card_eq_card (subset_univ U),card_univ,
        Fintype.card_fin]
    omega
  choose color mark using cover
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨e,good,p,he⟩ := common_color color A u (by simpa only [Fintype.card_fun,
    Fintype.card_fin] using enough)
  have miss j k : e j ∉ discard k := fun ht ↦
    (mem_sdiff.mp (good j)).2 (mem_biUnion.mpr ⟨k,mem_univ _,ht⟩)
  have atMark i j : a (p i) < f i (e j) ∧ f i (e j) ≤ b (p i) := by
    have hm := mark (e j) i
    rw [he] at hm
    exact hm
  have count k : (univ.filter fun i ↦ p i = k).card < u := by
    let j : Fin u := ⟨0,hu⟩
    by_contra! many
    apply miss j k
    refine mem_union_left _ (mem_qualified.mpr (many.trans (card_le_card ?_)))
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact mem_rows.mpr (atMark i j)
  obtain ⟨row,ord⟩ := distinct_colors p hu hz count
  refine ⟨⟨e.toEmbedding,row,fun i ↦ a (p (row i)),fun i ↦ b (p (row i)),
    fun _ _ lt ↦ sep _ _ (ord lt),fun i j ↦ atMark (row i) j⟩,?_⟩
  exact fun i j hbad ↦ miss j (p (row i)) (mem_union_right _ hbad)

/-- The finite selection argument uses only row-wise injectivity and the
bound on exceptions at one cut. The heavy intervals and the covering
intervals are the two outcomes of the same scan. -/
theorem selection (f : Fin z → Fin n → ℤ) (inj : ∀ i, Function.Injective (f i))
    (bad : ℤ → Finset (Fin n)) (hs : ∀ t, (bad t).card ≤ r)
    (hu : 0 < u) (hh : 0 < h) (hz : u*h ≤ z)
    (hd : 2^z * h ≤ d) (size : d * (3*r+z) + d^z * u ≤ n) :
    (∃ S : Strips f u h, ∀ i, S.path i ∉ bad (S.left i) ∧ S.path i ∉ bad (S.right i)) ∨
    (∃ S : Strips (Function.swap f) u h, ∀ i j, S.line j ∉ bad (S.right i)) := by
  obtain ⟨a,b,sep,small,full|cover⟩ := intervals f inj u r hu d
  · exact .inl (many f bad hs a b sep hu hh hd full)
  exact .inr (few f bad hs a b sep hu
    (lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hh) hd) hz size small cover)

end GroupOptimization.WallBridge.Sweep

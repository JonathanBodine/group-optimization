import GroupOptimization.Regular.Basic

/-!
# Counting distinct basis weights by deletion

For Paper II, Theorem 1.6. We avoid maintaining a chain of prefix bases.
On a spanning set with independent weight classes, a lightest
deletable row improves every basis omitting it. Deleting the row
preserves spanning and raises the smallest determinant magnitude.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {A : Mat ℚ p n} {u : Vec ℚ p} {D : Finset (Fin p)}

/-- A strict improvement in the entering row's weight strictly decreases
the absolute determinant whenever the exchange is possible. -/
def RespectsExchange (A : Mat ℚ p n) (u : Vec ℚ p) : Prop :=
  ∀ (r : Fin n → Fin p) (i : Fin p) (j : Fin n),
    minor A r ≠ 0 → normalize A r i j ≠ 0 → u i < u (r j) →
    |minor A (Function.update r j i)| < |minor A r|

/-- Within one weight class no row lies in the span of the others. -/
def IndependentClasses (A : Mat ℚ p n) (u : Vec ℚ p) (D : Finset (Fin p)) : Prop :=
  ∀ i ∈ D, A i ∉ Submodule.span ℚ (A '' {k | k ∈ D ∧ k ≠ i ∧ u k = u i})

private def BasisIn (A : Mat ℚ p n) (D : Finset (Fin p)) (r : Fin n → Fin p) : Prop :=
  minor A r ≠ 0 ∧ ∀ j, r j ∈ D

private noncomputable def values (A : Mat ℚ p n) (D : Finset (Fin p)) : Finset ℚ :=
  (univ.filter (BasisIn A D)).image fun r ↦ |minor A r|

private theorem mem_values {d : ℚ} :
    d ∈ values A D ↔ ∃ r, BasisIn A D r ∧ |minor A r| = d := by
  simp [values]

/-- The remaining rows still span after removing this row. -/
def Deletable (A : Mat ℚ p n) (D : Finset (Fin p)) (i : Fin p) : Prop :=
  i ∈ D ∧ ∃ r, minor A r ≠ 0 ∧ ∀ j, r j ∈ D.erase i

/-- The lightest deletable row improves *every* basis omitting it.
Each row used in the expansion can be removed by exchanging it for
the new row. At least one of them is heavier by class independence. -/
theorem least_deletable (ha : RespectsExchange A u) (hc : IndependentClasses A u D)
    {e : Fin p} (he : e ∈ D) (light : ∀ i, Deletable A D i → u e ≤ u i)
    {r : Fin n → Fin p} (hr : minor A r ≠ 0) (hd : ∀ j, r j ∈ D.erase e) :
    ∃ s, minor A s ≠ 0 ∧ (∀ j, s j ∈ D) ∧ |minor A s| < |minor A r| := by
  have exch (j) (hj : normalize A r e j ≠ 0) :
      minor A (Function.update r j e) ≠ 0 ∧
        ∀ k, Function.update r j e k ∈ D.erase (r j) := by
    refine ⟨by rw [minor_update hr]; exact mul_ne_zero hj hr,?_⟩
    intro k
    by_cases hk : k = j
    · rw [hk,Function.update_self]
      exact mem_erase.mpr ⟨(mem_erase.mp (hd j)).1.symm,he⟩
    rw [Function.update_of_ne hk]
    exact mem_erase.mpr ⟨fun h ↦ hk (minor_injective hr h),mem_of_mem_erase (hd k)⟩
  have heavy : ∃ j, normalize A r e j ≠ 0 ∧ u e < u (r j) := by
    by_contra! hn
    apply hc e he
    refine mem_span_of_support hr e fun j hj ↦ ?_
    have hm := mem_erase.mp (hd j)
    exact ⟨hm.2,hm.1,(hn j hj).antisymm (light _ ⟨hm.2,_,exch j hj⟩)⟩
  obtain ⟨j,hj,hlt⟩ := heavy
  exact ⟨_,(exch j hj).1,fun k ↦ mem_of_mem_erase ((exch j hj).2 k),ha r e j hr hj hlt⟩

private theorem delete_minimum (ha : RespectsExchange A u) (hc : IndependentClasses A u D)
    (h : ∃ r, BasisIn A D r) (hcard : n < D.card) :
    ∃ e ∈ D, (∃ r, BasisIn A (D.erase e) r) ∧ values A (D.erase e) ⊂ values A D := by
  obtain ⟨r,hr,hd⟩ := h
  have ne : (D.filter (Deletable A D)).Nonempty := by
    have small : (univ.image r).card ≤ n := card_image_le.trans (by simp)
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ D ⊆ univ.image r from
      fun h ↦ hcard.not_ge ((card_le_card h).trans small))
    obtain ⟨him,ho⟩ := mem_sdiff.mp hi
    refine ⟨i,mem_filter.mpr ⟨him,him,r,hr,fun j ↦ mem_erase.mpr ⟨?_,hd j⟩⟩⟩
    exact fun he ↦ ho (mem_image.mpr ⟨j,mem_univ _,he⟩)
  obtain ⟨e,he,hmin⟩ := exists_min_image _ u ne
  obtain ⟨hm,_,hdel⟩ := mem_filter.mp he
  refine ⟨e,hm,hdel,?_,?_⟩
  · intro d hd'
    obtain ⟨s,⟨hs,hsub⟩,rfl⟩ := mem_values.mp hd'
    exact mem_values.mpr ⟨s,⟨hs,fun k ↦ mem_of_mem_erase (hsub k)⟩,rfl⟩
  · intro hsub
    have nv : (values A D).Nonempty := ⟨_,mem_values.mpr ⟨r,⟨hr,hd⟩,rfl⟩⟩
    obtain ⟨t,⟨ht,ht'⟩,eq⟩ := mem_values.mp (hsub (min'_mem _ nv))
    obtain ⟨s,hs,hs',lt⟩ := least_deletable ha hc hm
      (fun i hi ↦ hmin i (mem_filter.mpr ⟨hi.1,hi⟩)) ht ht'
    exact lt.not_ge (eq.trans_le (min'_le _ _ (mem_values.mpr ⟨s,⟨hs,hs'⟩,rfl⟩)))

private theorem count_values {D : Finset (Fin p)} (ha : RespectsExchange A u) (hc : IndependentClasses A u D)
    (h : ∃ r, BasisIn A D r) : D.card + 1 ≤ n + (values A D).card := by
  by_cases hcard : n < D.card
  · obtain ⟨e, he, h', ht⟩ := delete_minimum ha hc h hcard
    have hc' : IndependentClasses A u (D.erase e) := by
      intro i hi him
      apply hc i (mem_of_mem_erase hi)
      refine Submodule.span_mono (Set.image_mono ?_) him
      exact fun _ hk ↦ ⟨mem_of_mem_erase hk.1, hk.2⟩
    have ih := count_values ha hc' h'
    have hlt := card_lt_card ht
    rw [card_erase_of_mem he] at ih
    omega
  · obtain ⟨r, hr⟩ := h
    have hpos := card_pos.mpr (show (values A D).Nonempty from
      ⟨_, mem_values.mpr ⟨r, hr, rfl⟩⟩)
    omega
termination_by D.card
decreasing_by exact card_erase_lt_of_mem he

/-- A spanning set with independent weight classes witnesses at least
one plus its nullity many distinct nonzero maximal minor magnitudes. -/
theorem count_magnitudes (ha : RespectsExchange A u) (hc : IndependentClasses A u D)
    {r : Fin n → Fin p} (hr : minor A r ≠ 0) (hD : ∀ j, r j ∈ D) :
    D.card + 1 ≤ n + (magnitudes A).card := by
  apply (count_values ha hc ⟨r, hr, hD⟩).trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro d hd
  obtain ⟨s, hs, rfl⟩ := mem_values.mp hd
  exact mem_erase.mpr ⟨abs_ne_zero.mpr hs.1, mem_image.mpr ⟨s, mem_univ _, rfl⟩⟩

end GroupOptimization.Regular

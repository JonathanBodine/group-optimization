import TrimodularIP.Representatives.BalancedSigns

/-! # Selecting four widely separated witnesses on a walk -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}
  {E : κ → κ → ℤ → Prop} {m n l k : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

def Far (n l k : ℕ) : Prop :=
  (l+3 < k ∧ k-l+3 < n) ∨ (k+3 < l ∧ l-k+3 < n)

theorem Far.symm (h : Far n l k) : Far n k l := Or.symm h

omit [Fintype κ] in
theorem Shortest.far (hh : Shortest E n v w) (hs : SignedEdges E)
    (hl : l < n) (hk : k < n) (hd : Far n l k)
    (ha : Near E (v l) a) (hb : Near E (v k) b) (hab : Near E a b) : False := by
  have aux {l k : ℕ} {a b : κ} (hl : l < n) (hk : k < n) (hd : l+3 < k ∧ k-l+3 < n)
      (ha : Near E (v l) a) (hb : Near E (v k) b) (hab : Near E a b) : False := by
    obtain ⟨x,hx,s,hs',p⟩ := ha.walk hs (hh.sign l hl.le)
    obtain ⟨y,hy,t,ht,q⟩ := hab.walk hs hs'
    obtain ⟨z,hz,u,hu,r⟩ := (hb.symm hs).walk hs ht
    have := hh.distance hs (by omega) hk.le (by omega) ((p.trans q).trans r) hu
    omega
  rcases hd with hd|hd
  · exact aux hl hk hd ha hb hab
  exact aux hk hl hd hb ha (hab.symm hs)

theorem distant_indices {α : Type} {T : Finset α} (M : ℕ → Finset α) (f : α → ℕ)
    (hsize : ∀ l < n, (M l).card ≤ 4) (hf : ∀ x ∈ T, f x < n ∧ x ∈ M (f x))
    (hcard : 32 * (k-1) < T.card) :
    ∃ U ⊆ T, U.card = k ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Far n (f x) (f y) := by
  induction k generalizing T with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hmin⟩ := T.exists_min_image f (card_pos.mp (by omega))
    by_cases hk : k = 0
    · subst k; exact ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩
    let J := ((range 4).image (fun i ↦ f x + i) ∪ (range 4).image (fun i ↦ n-(i+1))) ∩ range n
    have hj : J.card ≤ 8 := by
      apply le_trans (card_le_card inter_subset_left)
      apply le_trans (card_union_le _ _)
      exact le_trans (Nat.add_le_add card_image_le card_image_le) (by simp)
    let D := J.biUnion M
    have hd : D.card ≤ 32 := by
      have hu := card_biUnion_le_card_mul J M 4 (fun i hi ↦ hsize i (mem_range.mp (mem_inter.mp hi).2))
      exact le_trans hu (by omega)
    have hc : 32 * (k-1) < (T \ D).card := by
      have hu : T ⊆ T \ D ∪ D := by
        intro y hy
        by_cases h : y ∈ D
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
      have := (card_le_card hu).trans (card_union_le _ _)
      omega
    obtain ⟨U,hu,hk',hfar⟩ := ih (fun y hy ↦ hf y (mem_sdiff.mp hy).1) hc
    have far (y) (hy : y ∈ U) : Far n (f x) (f y) := by
      obtain ⟨hy',hn⟩ := mem_sdiff.mp (hu hy)
      obtain ⟨hlt,hm⟩ := hf _ hy'
      have hle := hmin y hy'
      apply Or.inl
      by_contra h
      apply hn
      refine mem_biUnion.mpr ⟨f y, mem_inter.mpr ⟨?_,mem_range.mpr hlt⟩,hm⟩
      by_cases hs : f x + 3 < f y
      · exact mem_union_right _ (mem_image.mpr ⟨n-f y-1,mem_range.mpr (by omega),by omega⟩)
      exact mem_union_left _ (mem_image.mpr ⟨f y-f x,mem_range.mpr (by omega),by omega⟩)
    have hxu : x ∉ U := fun h ↦ by have := far x h; unfold Far at this; omega
    refine ⟨insert x U,insert_subset hx (hu.trans sdiff_subset),
      by rw [card_insert_of_notMem hxu,hk'],?_⟩
    intro y hy0 z hz0 hne
    rcases mem_insert.mp hy0 with rfl|hy <;> rcases mem_insert.mp hz0 with rfl|hz
    · exact (hne rfl).elim
    · exact far z hz
    · exact (far y hy).symm
    exact hfar y hy z hz hne

end GroupOptimization.TrimodularIP.Representatives

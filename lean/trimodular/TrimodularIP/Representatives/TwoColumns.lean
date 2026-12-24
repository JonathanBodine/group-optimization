import TrimodularIP.Representatives.OppositePair

/-!
# Two inverse columns suffice for opposite signs

No exclusive position can see every aligned column. Otherwise that position
is a signed copy of b on the entire space, yet it vanishes on the second
circuit. An exclusive position meeting the largest number of columns and
one meeting a missed column give two incomparable incidence sets.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives.ReducedPair

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {a b : ι} {B : Set ι}
  {q r : ι → ℤ} {g : B → ι → ℤ}

/-- Recover the coordinates from the normalized first column and the
other columns with either pivot sign. -/
theorem expansion (h : ReducedPair V a b q r) (hB : CoordBasis V (insert a B))
    (hz : ∀ i ∈ B, q i = 0) (hg : ∀ j : B, Aligned V B a b j q (g j))
    {v : ι → ℝ} (hv : v ∈ V) :
    v = v a • realVec q + ∑ j : B, (v j / (g j j : ℝ)) • realVec (g j) := by
  apply hB.sep.ext hv
    (V.add_mem (V.smul_mem _ h.first.elementary.mem)
      (V.sum_mem fun j _ ↦ V.smul_mem _ (hg j).col.mem))
  intro i hi
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVec_apply, Finset.sum_apply]
  rcases hi with rfl | hi
  · simp [h.qa, (hg _).zero]
  let j : B := ⟨i, hi⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have hj : (g j j : ℝ) ≠ 0 := by exact_mod_cast (hg j).col.nz
    rw [hz i hi, Int.cast_zero, mul_zero, zero_add]
    exact (div_mul_cancel₀ _ hj).symm
  · intro k _ hkj
    have hik : i ≠ k.val := fun e ↦ hkj (Subtype.ext e.symm)
    simp [(hg k).col.off i (.inr hi) hik]

theorem missed (h : ReducedPair V a b q r) (hB : CoordBasis V (insert a B))
    (hz : ∀ i ∈ B, q i = 0) (hg : ∀ j : B, Aligned V B a b j q (g j))
    {i : ι} (hi : i ∈ exclusive q r) : ∃ j : B, g j i = 0 := by
  by_contra! he
  have hcol (j : B) : g j i = q i := ((hg j).entry i hi.1).resolve_left (he j)
  have hf : realVec r i = (q i : ℝ) * realVec r b := by
    have H := h.expansion hB hz hg h.second.elementary.mem
    conv => lhs; rw [H]
    conv => rhs; rhs; rw [H]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, realVec_apply,
      h.qb, Int.cast_one, mul_one, mul_add, Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [hcol, (hg j).one, Int.cast_one, mul_one, mul_comm]
  have hin : (q i : ℝ) ≠ 0 := by exact_mod_cast hi.1
  simp [hi.2, h.rb, hin] at hf

/-- The two witnesses x,y each meet exactly one of the chosen columns
j,k. This is the small restriction behind the square of corner forms. -/
theorem incomparable (h : ReducedPair V a b q r) (hB : CoordBasis V (insert a B))
    (hz : ∀ i ∈ B, q i = 0) (hg : ∀ j : B, Aligned V B a b j q (g j)) :
    ∃ (j k : B) (x y : ι), j ≠ k ∧ x ∈ exclusive q r ∧ y ∈ exclusive q r ∧
      g j x = q x ∧ g k x = 0 ∧ g j y = 0 ∧ g k y = q y := by
  let touched := fun i ↦ univ.filter fun j : B ↦ g j i ≠ 0
  let X := (exclusive q r).toFinset
  have hX : X.Nonempty := Set.toFinset_nonempty.mpr h.exclusive_nonempty
  obtain ⟨x, hx, hmax⟩ := exists_max_image X (fun i ↦ (touched i).card) hX
  have hx' : x ∈ exclusive q r := Set.mem_toFinset.mp hx
  obtain ⟨k, hk⟩ := h.missed hB hz hg hx'
  obtain ⟨y, hy, hky⟩ := h.meets_exclusive (hg k).col.circ (hg k).zero
  have hnot : ¬ touched x ⊆ touched y := by
    intro hs
    have hlt : touched x ⊂ touched y := by
      refine ⟨hs, fun h' ↦ ?_⟩
      exact (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ k, hky⟩))).2 hk
    exact (card_lt_card hlt).not_ge (hmax y (Set.mem_toFinset.mpr hy))
  obtain ⟨j, hj, hj'⟩ := not_subset.mp hnot
  have hjx := (mem_filter.mp hj).2
  have hjy : g j y = 0 := by simpa [touched] using hj'
  have hjk : j ≠ k := by rintro rfl; contradiction
  exact ⟨j, k, x, y, hjk, hx', hy, ((hg j).entry x hx'.1).resolve_left hjx, hk, hjy,
    ((hg k).entry y hy.1).resolve_left hky⟩

/-- The two selected columns and the positions distinguishing them. -/
structure Cross (V : Submodule ℝ (ι → ℝ)) (a b : ι) where
  q : ι → ℤ
  r : ι → ℤ
  u : ι → ℤ
  v : ι → ℤ
  B : Set ι
  j : ι
  k : ι
  x : ι
  y : ι
  pair : ReducedPair V a b q r
  basis : CoordBasis V (insert a B)
  hz : ∀ i ∈ B, q i = 0
  hj : j ∈ B
  hk : k ∈ B
  hjk : j ≠ k
  hx : x ∈ exclusive q r
  hy : y ∈ exclusive q r
  left : Aligned V B a b j q u
  right : Aligned V B a b k q v
  ux : u x = q x
  vx : v x = 0
  uy : u y = 0
  vy : v y = q y

theorem cross (h : ReducedPair V a b q r) (hV : UnitSpace V) :
    Nonempty (Cross V a b) := by
  obtain ⟨C, ha, hz, hB⟩ := adaptedBasis hV h.first (show q a ≠ 0 by simp [h.qa])
  choose f hf using h.alignedColumn hV hB ha hz
  obtain ⟨j, k, x, y, hjk, hx, hy, h₁, h₂, h₃, h₄⟩ := h.incomparable hB hz hf
  exact ⟨⟨q, r, f j, f k, C, j, k, x, y, h, hB, hz, j.property, k.property,
    fun e ↦ hjk (Subtype.ext e), hx, hy, hf j, hf k, h₁, h₂, h₃, h₄⟩⟩

namespace Cross

variable (w : Cross V a b)

/-- The first two pivot positions have a diagonal minor. -/
theorem at_j : w.v w.j = 0 := w.right.col.off _ (.inr w.hj) w.hjk

theorem at_k : w.u w.k = 0 := w.left.col.off _ (.inr w.hk) w.hjk.symm

theorem span_on_three {z : ι → ℝ} (hz : z ∈ V)
    (hs : ∀ i ∈ w.B, i ≠ w.j → i ≠ w.k → z i = 0) :
    ∃ t s : ℝ, z = z a • realVec w.q + t • realVec w.u + s • realVec w.v := by
  let t := z w.j / (w.u w.j : ℝ)
  let s := z w.k / (w.v w.k : ℝ)
  have tj : t * w.u w.j = z w.j := div_mul_cancel₀ _ (by exact_mod_cast w.left.col.nz)
  have sk : s * w.v w.k = z w.k := div_mul_cancel₀ _ (by exact_mod_cast w.right.col.nz)
  refine ⟨t, s, w.basis.sep.ext hz
    (V.add_mem (V.add_mem (V.smul_mem _ w.pair.first.elementary.mem)
      (V.smul_mem _ w.left.col.mem)) (V.smul_mem _ w.right.col.mem)) ?_⟩
  intro i hi
  rcases hi with rfl | hi
  · simp [w.pair.qa, w.left.zero, w.right.zero]
  by_cases hj : i = w.j
  · subst i
    simp [w.hz _ hi, w.at_j, tj]
  by_cases hk : i = w.k
  · subst i
    simp [w.hz _ hi, w.at_k, sk]
  simp [hs i hi hj hk, w.hz i hi, w.left.col.off i (.inr hi) hj, w.right.col.off i (.inr hi) hk]

/-- Pivot simultaneously on the two exclusive rows x,y. Vanishing at
these and on the other basis positions leaves a single line. -/
theorem doublePivot : Circuit V (w.q - w.u - w.v) := by
  have hm : realVec (w.q - w.u - w.v) ∈ V := by
    rw [show realVec (w.q - w.u - w.v) = realVec w.q - realVec w.u - realVec w.v by ext; simp]
    exact V.sub_mem (V.sub_mem w.pair.first.elementary.mem w.left.col.mem) w.right.col.mem
  refine circuitOfZeroRows hm (a := a)
    (by simp [w.pair.qa, w.left.zero, w.right.zero]) ?_
  intro z hz ha he
  have hz' (i : ι) (hi : i ∈ w.B) (hj : i ≠ w.j) (hk : i ≠ w.k) : z i = 0 :=
    he i (by simp [w.hz i hi, w.left.col.off i (.inr hi) hj, w.right.col.off i (.inr hi) hk])
  obtain ⟨t, s, eq⟩ := w.span_on_three hz hz'
  rw [ha, zero_smul, zero_add] at eq
  have hx := he w.x (by simp [w.ux, w.vx])
  have hy := he w.y (by simp [w.uy, w.vy])
  rw [eq] at hx hy
  have ht : t = 0 := by simpa [w.ux, w.vx, w.hx.1] using hx
  have hs : s = 0 := by simpa [w.uy, w.vy, w.hy.1] using hy
  rw [eq, ht, hs, zero_smul, zero_smul, zero_add]

theorem pivot_active (i : ι) (hi : w.q i = 0) (hr : w.r i ≠ 0) :
    (w.q - w.u - w.v) i ≠ 0 := by
  have hp : OppositePair V a b w.q (w.q - w.u - w.v) :=
    ⟨w.pair.first, w.doublePivot, w.pair.qa, w.pair.qb,
      by simp [w.pair.qa, w.left.zero, w.right.zero],
      by norm_num [w.pair.qb, w.left.one, w.right.one]⟩
  exact (w.pair.minimal _ _ hp (show i ∈ support w.q ∪ support w.r from .inr hr)).resolve_left
    (fun h ↦ h hi)

/-- Any further basis position would disappear from both witnesses
after the double pivot, contrary to the minimal restriction. -/
theorem no_more (i : ι) (hi : i ∈ w.B) (hj : i ≠ w.j) (hk : i ≠ w.k) :
    False := by
  have qi := w.hz _ hi
  have ri : w.r i ≠ 0 := by
    by_contra he
    obtain ⟨t, ht, heq, _⟩ := w.basis.col i (.inr hi)
    have h := w.pair.full t ht (show i ∈ support t by simp [heq])
    exact (h.resolve_left (fun h' ↦ h' qi)) he
  apply w.pivot_active i qi ri
  simp [qi, w.left.col.off i (.inr hi) hj, w.right.col.off i (.inr hi) hk]

theorem span {z : ι → ℝ} (hz : z ∈ V) :
    ∃ t s : ℝ, z = z a • realVec w.q + t • realVec w.u + s • realVec w.v :=
  w.span_on_three hz (fun i hi hj hk ↦ (w.no_more i hi hj hk).elim)

end Cross
end GroupOptimization.TrimodularIP.Representatives.ReducedPair

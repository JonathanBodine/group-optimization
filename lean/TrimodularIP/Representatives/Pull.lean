import TrimodularIP.Representatives.Marked
import TrimodularIP.Representatives.FromSplit

/-! # Extracting a representative on the original coordinates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {h k r q : ι → ℤ} {p : ℕ} {D : Set ι}
  {x b : ι → ℝ} {δ β : ℝ}

theorem hide_dot {A : Type} [CommRing A] (D : Set ι) (x y : ι → A) :
    hide D x ⬝ᵥ y = x ⬝ᵥ hide D y := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ D <;> simp [hi]

def pull (D : Set ι) (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) :=
  hide D fun i ↦ hide T g (.inl i)

theorem pull_eval (D : Set ι) (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) (x : ι → ℝ) :
    realVec (pull D T g) ⬝ᵥ x = realVec g ⬝ᵥ hide T (pad κ (hide D x)) := by
  rw [pull,← hide_realVec,hide_dot,← hide_dot T,hide_realVec]
  simp [pad,dotProduct,Fintype.sum_sum_type]

theorem pull_int (D : Set ι) (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) (v : ι → ℤ) :
    pull D T g ⬝ᵥ v = g ⬝ᵥ hide T (pad κ (hide D v)) := by
  rw [pull,hide_dot,← hide_dot T]
  simp [pad,dotProduct,Fintype.sum_sum_type]

omit [Fintype ι] in
theorem hide_mono {α : Type} [Preorder α] [Zero α] {x y : ι → α}
    (D : Set ι) (h : x ≤ y) : hide D x ≤ hide D y := by
  intro i
  by_cases hi : i ∈ D
  · simp [hi]
  simpa [hi] using h i

omit [Fintype ι] in
theorem pad_mono {α : Type} [Preorder α] [Zero α] (κ : Type) {x y : ι → α}
    (h : x ≤ y) : pad κ x ≤ pad κ y := by
  rintro (i|j)
  · exact h i
  · exact le_rfl

theorem restricted_mass (r : ι → ℤ) (hx : 0 ≤ x) :
    ∑ i ∈ (support r).toFinset, x i ≤ cost (realVec r) x := by
  rw [cost, ← sum_subset (subset_univ (support r).toFinset) (by
    intro i _ hi; simp at hi; simp [hi])]
  refine sum_le_sum fun i hi ↦ ?_
  have hn : r i ≠ 0 := by simpa using hi
  have hle : 1 ≤ |realVec r i| := by
    rw [realVec_apply]
    exact_mod_cast (show 1 ≤ |r i| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  exact le_mul_of_one_le_left (hx i) hle

/-- Omitted original positions: the split support and the original
indices discarded by the coloring reduction in the expanded space. -/
def omittedPositions (D : Set ι) (T : Set (ι ⊕ κ)) : Set ι :=
  D ∪ {i | Sum.inl i ∈ T}

omit [Fintype ι] [Fintype κ] in
theorem pull_zero (D : Set ι) (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) :
    ∀ i ∈ omittedPositions D T, pull D T g i = 0 := by
  intro i hi
  by_cases h : i ∈ D
  · simp [pull,h]
  have ht : Sum.inl i ∈ T := hi.resolve_left h
  simp [pull,h,ht]

/-- The full projected box is allowed, even if there is no lift inside
the original box. The returned form vanishes on the omitted coordinates. -/
theorem Expansion.projectedBox (e : Expansion V D F p h k r) (hb : 0 ≤ b)
    (hc : Covers (project V D) p k b 18) (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) (a : ι → ℤ),
      T ⊆ (support (pad κ r))ᶜ ∧ Disjoint T (internal ι κ : Set (ι ⊕ κ)) ∧
      ColoringProblem (project (expanded V D F) T) (internal ι κ) p (pad κ r) g
        (support (pad κ r))ᶜ (row (pad κ b)) (1/12) 18 ∧
      (∀ i ∈ omittedPositions D T, a i = 0) ∧
      (∀ v : ι → ℤ, realVec v ∈ V → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      ∀ z ∈ project V (omittedPositions D T), -x ≤ z → z ≤ x →
        realVec a ⬝ᵥ z ≤ 3 * cost (realVec r) (hide D x) + 36 * (b ⬝ᵥ hide D x) := by
  obtain ⟨T,g,htr,hti,P⟩ := e.problem hb hc (δ := 1/12) (by norm_num) (by norm_num)
  obtain ⟨c,G,_,hg,hbox⟩ := P.box
    (fun _ _ hh ↦ dotProduct_nonneg_of_nonneg (pad_nn κ hb) hh)
  let i : Fin p := ⟨0,P.pos⟩
  refine ⟨T,g,_,htr,hti,P,pull_zero D T (G i),fun v hv ↦ ?_,fun z hz hl hu ↦ ?_⟩
  · have hmem : realVec (hide T (expandVec D F v)) ∈ project (expanded V D F) T := by
      rw [← hide_realVec]
      exact hide_mem _ (expand_mem _ _ hv)
    have hgz : ∀ j ∈ T, gain (internal ι κ) (pad κ r) j = 0 := by
      intro j hj
      have hnot : j ∉ internal ι κ := fun h ↦ Set.disjoint_left.mp hti hj h
      simp [gain,indicatorRow,hnot,show pad κ r j = 0 from not_ne_iff.mp (htr hj)]
    have he := hg.congr i _ hmem
    rw [dot_hide hgz, e.value hv, hide_hide, Set.union_comm,← hide_hide,hide_expand,graph_zero] at he
    rw [pull_int]
    exact he
  · let Y := fun u : ι → ℝ ↦ hide T (pad κ (hide D u))
    have mem (u : ι → ℝ) (hm : u ∈ V) :
        Y u ∈ project (project (expanded V D F) T) (internal ι κ) := by
      rw [project_comm,expanded_project]
      have he : pad κ (hide D u) = graphMap (0 : κ → ι → ℤ) (hide D u) := by
        ext j
        cases j <;> simp [pad]
      unfold Y
      rw [he]
      exact hide_mem _ (graphMap_mem _ (hide_mem _ hm))
    have hneg : -Y x = Y (-x) := by
      have he : pad κ (-hide D x) = -pad κ (hide D x) := by
        ext j
        cases j <;> simp [pad]
      unfold Y
      rw [hide_neg,he,hide_neg]
    have hy : -Y x ≤ Y z := by
      rw [hneg]
      exact hide_mono _ (pad_mono _ (hide_mono _ hl))
    have hmem : Y z ∈ project (project (expanded V D F) T) (internal ι κ) := by
      obtain ⟨w,hw,rfl⟩ := mem_project.mp hz
      have he : Y (hide (omittedPositions D T) w) = Y w := by
        ext j
        cases j with
        | inl j =>
          by_cases hj : j ∈ D <;> by_cases ht : Sum.inl j ∈ T <;>
            simp [Y,hide,pad,omittedPositions,hj,ht]
        | inr j => simp [Y,hide,pad]
      rw [he]
      exact mem w hw
    have hz' := hbox i _ (mem _ hx) _ hmem hy (hide_mono _ (pad_mono _ (hide_mono _ hu)))
    simp only [show (support (pad κ r))ᶜᶜ = support (pad κ r) by ext; simp, show 3 / (1 / 12 : ℝ) = 36 by norm_num] at hz'
    have hy' : 0 ≤ pad κ (hide D x) := pad_nn _ (hide_nonneg _ hn)
    have hh : Y x ≤ pad κ (hide D x) := hide_le hy' T
    have hprice : row (pad κ b) (Y x) ≤ b ⬝ᵥ hide D x :=
      (subprice (pad_nn κ hb) hh).trans_eq (dot_pad κ b _)
    have hmass : ∑ j ∈ (support (pad κ r)).toFinset, Y x j ≤ cost (realVec r) (hide D x) := by
      have hp := (sum_le_sum (s := (support (pad κ r)).toFinset) (fun j _ ↦ hh j)).trans
        (restricted_mass (pad κ r) hy')
      simpa [cast_pad,cost,pad,Fintype.sum_sum_type] using hp
    rw [pull_eval]
    exact hz'.trans (add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num))
      (mul_le_mul_of_nonneg_left hprice (by norm_num)))

theorem Expansion.boundBox (e : Expansion V D F p h k r) (hb : 0 ≤ b)
    (hc : Covers (project V D) p k b 18) (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ a : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ V → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      ∀ z ∈ V, -x ≤ z → z ≤ x →
        realVec a ⬝ᵥ z ≤ 3 * cost (realVec r) (hide D x) + 36 * (b ⬝ᵥ hide D x) := by
  obtain ⟨T,_,a,_,_,_,ha,he,hz⟩ := e.projectedBox hb hc hx hn
  refine ⟨a,he,fun z hmem hl hu ↦ ?_⟩
  have hle := hide_le hn (omittedPositions D T)
  have hlow := hide_mono (omittedPositions D T) hl
  rw [hide_neg] at hlow
  have h := hz _ (hide_mem _ hmem) ((neg_le_neg hle).trans hlow) ((hide_mono _ hu).trans hle)
  have hfix : hide (omittedPositions D T) a = a := by
    ext i
    by_cases hi : i ∈ omittedPositions D T <;> simp [hi,ha]
  rwa [← hide_dot,hide_realVec,hfix] at h

end GroupOptimization.TrimodularIP.Representatives

import TrimodularIP.Linkage.Avoid
import TrimodularIP.Caps.Spokes

/-! # A generic perturbation keeping one edge tied -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


open Filter Topology

variable {i j k : ι} {P c : Form n} {Z : Set ι}

/-- On any subspace defined by zero positions, annihilation by c implies
annihilation by every position in Z. -/
def RelativeGeneric (D : Matrix ι (Fin n) ℤ) (Z : Set ι) (c : Form n) :=
  ∀ A, (∀ y, Fixed D A y → c y = 0) → ∀ y, Fixed D A y → Fixed D Z y

omit [Fintype ι] in
theorem perturbWithin (D : Matrix ι (Fin n) ℤ) (Z : Set ι) (W : Finset (Fin n → ℝ)) :
    ∃ f : Form n, Increasing D f ∧ (∀ y, Fixed D Z y → f y = 0) ∧
      ∀ y ∈ W, ¬ Fixed D Z y → f y ≠ 0 := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ ↦ le_rfl,fun _ _ ↦ rfl,by simp⟩
  | @insert y W _ ih =>
    obtain ⟨f,hf,hz,hn⟩ := ih
    by_cases hy : Fixed D Z y
    · exact ⟨f,hf,hz,fun z hz' hne ↦ hn z ((mem_insert.mp hz').resolve_left
        (fun h ↦ hne (h.symm ▸ hy))) hne⟩
    unfold Fixed at hy
    push Not at hy
    obtain ⟨i,hi,hi'⟩ := hy
    let P := position D i
    have hw (z : ↥(insert y W)) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Fixed D Z z.val → (f + t • P) z.val ≠ 0 := by
      by_cases hz : Fixed D Z z.val
      · simp [hz]
      have he : f z.val ≠ 0 ∨ P z.val ≠ 0 := by
        rcases mem_insert.mp z.property with h|h
        · right;rw [h];exact hi'
        exact .inl (hn _ h hz)
      exact (avoid_change _ he).mono fun _ h _ ↦ h
    obtain ⟨t,ht,hp⟩ := ((eventually_all.mpr hw).and self_mem_nhdsWithin).exists
    refine ⟨f + t • P,fun z h ↦ add_nonneg (hf z h)
      (mul_nonneg (show 0 < t from hp).le (h i)),?_,fun z h ↦ ht ⟨z,h⟩⟩
    intro z h
    simp [P,hz z h,h i hi]

/-- Preserve strict positivity on a finite family of differences.
Use Z = univ to break all ties, or Z the common zeros of an edge to retain it. -/
theorem refineCost (D : Matrix ι (Fin n) ℤ) (Z : Set ι) (c : Form n)
    (W : Finset (Fin n → ℝ)) :
    ∃ g : Form n, (∀ y, 0 ≤ realMat D *ᵥ y → c y ≤ g y) ∧
      (∀ y, Fixed D Z y → g y = c y) ∧ RelativeGeneric D Z g ∧
      ∀ y ∈ W, 0 < c y → 0 < g y := by
  have ex (A : Set ι) : ∃ y, Fixed D A y ∧
      ((∃ v, Fixed D A v ∧ ¬ Fixed D Z v) → ¬ Fixed D Z y) := by
    by_cases h : ∃ v, Fixed D A v ∧ ¬ Fixed D Z v
    · obtain ⟨v,hv,hv'⟩ := h
      exact ⟨v,hv,fun _ ↦ hv'⟩
    exact ⟨0,fun _ _ ↦ map_zero _,fun e ↦ (h e).elim⟩
  choose y hy hy' using ex
  obtain ⟨f,hf,hz,hn⟩ := perturbWithin D Z (univ.image y)
  have avoid (A : Set ι) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Fixed D Z (y A) → (c + t • f) (y A) ≠ 0 := by
    by_cases h : Fixed D Z (y A)
    · simp [h]
    exact (avoid_change _ (Or.inr (hn _ (mem_image_of_mem y (mem_univ A)) h) :
      c (y A) ≠ 0 ∨ f (y A) ≠ 0)).mono fun _ h _ ↦ h
  have pos (z : W) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c z.val → 0 < (c + t • f) z.val := by
    by_cases h : 0 < c z.val
    · exact (small_change z.val c f (Ioi_mem_nhds h)).mono fun _ h _ ↦ h
    simp [h]
  obtain ⟨t,⟨ht,ht'⟩,hp⟩ := (((eventually_all.mpr avoid).and
    (eventually_all.mpr pos)).and self_mem_nhdsWithin).exists
  refine ⟨c + t • f,fun z h ↦ le_add_of_nonneg_right
    (mul_nonneg (show 0 < t from hp).le (hf z h)),fun z h ↦ by simp [hz z h],?_,
    fun z h ↦ ht' ⟨z,h⟩⟩
  intro A he v hv
  by_contra h
  exact ht A (hy' A ⟨v,hv,h⟩) (he _ (hy A))

theorem refineLifts (h : LocalData D F γ I) (hf : Free D I c) (Z : Set ι) :
    ∃ g : Form n, (∀ y, 0 ≤ realMat D *ᵥ y → c y ≤ g y) ∧
      (∀ y, Fixed D Z y → g y = c y) ∧ RelativeGeneric D Z g ∧ Free D I g ∧
      ∀ i ∈ I, ∀ x ∈ Lifts D I i, Lower D I g i (g x) → Lower D I c i (c x) := by
  let V := I.biUnion fun i ↦ (finite_lifts h i).toFinset
  let W := (V ×ˢ V).image fun q ↦ realVec q.1 - realVec q.2
  obtain ⟨g,hg,hz,hr,hp⟩ := refineCost D Z c W
  refine ⟨g,hg,hz,hr,fun y hy ↦ (hf y hy).trans (hg _ hy.1),?_⟩
  rintro i hi _ ⟨r,hr,rfl⟩ hlo
  apply (lift_lower h hi hf).mpr
  intro s hs
  by_contra! hn
  have mem {q} (hq : IsLift D I i q) : q ∈ V := mem_biUnion.mpr
    ⟨i,hi,by simpa using hq⟩
  have hgt := hp (realVec r - realVec s) (mem_image.mpr ⟨(r,s),mem_product.mpr ⟨mem hr,mem hs⟩,rfl⟩)
    (by simpa using sub_pos.mpr hn)
  simp only [map_sub,sub_pos] at hgt
  exact hgt.not_ge (hlo _ (lift_mem h hs))

theorem genericLifts (h : LocalData D F γ I) (hf : Free D I c) :
    ∃ g : Form n, Generic D g ∧ Free D I g ∧
      ∀ i ∈ I, ∀ x ∈ Lifts D I i, Lower D I g i (g x) → Lower D I c i (c x) := by
  obtain ⟨g,_,_,hr,hg,hmin⟩ := refineLifts h hf Set.univ
  refine ⟨g,fun A ha y hy ↦ ?_,hg,hmin⟩
  apply h.rows.rounding.injective
  rw [mulVec_zero]
  exact funext fun i ↦ hr A ha y hy i (Set.mem_univ i)

end GroupOptimization.TrimodularIP.Caps

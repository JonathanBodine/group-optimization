import TrimodularIP.Caps.Common

/-! # Simultaneous minimization of intersecting free rows (Claim 7.B) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


open Filter Topology

variable {R : Finset κ} {p : τ → ι} {i : ι} {c g : Form n} {a : κ}

/-- Perturb a free cost with a second free cost. Every minimizing lift
for the new cost remains a minimizer of the first cost. -/
theorem lexicographic (h : LocalData D F γ I) (hc : Free D I c) (hg : Free D I g) :
    ∃ t : ℝ, 0 < t ∧ Free D I (c + t • g) ∧
    ∀ i ∈ I, ∀ x ∈ Lifts D I i, Lower D I (c + t • g) i ((c + t • g) x) →
      Lower D I c i (c x) := by
  let V := I.biUnion fun i ↦ (finite_lifts h i).toFinset
  let W := (V ×ˢ V).image fun q ↦ realVec q.1 - realVec q.2
  have pos (z : W) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c z.val → 0 < (c + t • g) z.val := by
    by_cases h : 0 < c z.val
    · exact (small_change z.val c g (Ioi_mem_nhds h)).mono fun _ h _ ↦ h
    simp [h]
  obtain ⟨t,ht,hp⟩ := ((eventually_all.mpr pos).and self_mem_nhdsWithin).exists
  have hp' : 0 < t := hp
  refine ⟨t,hp',fun y hy ↦ add_nonneg (hc y hy) (mul_nonneg hp'.le (hg y hy)),?_⟩
  rintro i hi _ ⟨r,hr,rfl⟩ hlo
  apply (lift_lower h hi hc).mpr
  intro s hs
  by_contra! hn
  have mem {q} (hq : IsLift D I i q) : q ∈ V := mem_biUnion.mpr
    ⟨i,hi,by simpa using hq⟩
  have hgt := ht ⟨realVec r - realVec s,mem_image.mpr
    ⟨(r,s),mem_product.mpr ⟨mem hr,mem hs⟩,rfl⟩⟩ (by simpa using sub_pos.mpr hn)
  simp only [map_sub,sub_pos] at hgt
  exact hgt.not_ge (hlo _ (lift_mem h hs))

/-- Keep the prescribed lift by adding the sum of its zero positions as
a secondary cost, then perturb generically. -/
theorem prescribeLift (h : LocalData D F γ I) (hc : Free D I c) (hi : i ∈ I)
    (hx : x ∈ Lifts D I i) (hm : Lower D I c i (c x)) :
    ∃ g : Form n, Generic D g ∧ Free D I g ∧
      (∀ j ∈ I, ∀ y ∈ Lifts D I j, Lower D I g j (g y) → Lower D I c j (c y)) ∧
      ∀ y ∈ Lifts D I i, Lower D I g i (g y) → y = x := by
  let Z := univ.filter (fun k ↦ position D k x = 0)
  let f := ∑ k ∈ Z, position D k
  have nonneg (z) (hz : 0 ≤ realMat D *ᵥ z) : 0 ≤ f z := by
    simp only [f,LinearMap.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ hz k
  have hz : f x = 0 := by
    simp only [f,LinearMap.sum_apply]
    exact sum_eq_zero fun _ hk ↦ (mem_filter.mp hk).2
  obtain ⟨t,ht,hf,hf'⟩ := lexicographic h hc (g := f) (fun y hy ↦ nonneg _ hy.1)
  obtain ⟨g,hg,hg',hl⟩ := genericLifts h hf
  refine ⟨g,hg,hg',fun j hj y hy hy' ↦ hf' j hj y hy (hl j hj y hy hy'),?_⟩
  intro y hy hy'
  have hl' := hl i hi y hy hy' _ (liftFiber h hx)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hz,mul_zero,add_zero] at hl'
  have hfy := liftFiber h hy
  have he : f y = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (show t * f y ≤ 0 by linarith [hm _ hfy]) ht) (nonneg _ hfy.1)
  have hpy : position D i y = 1 := (pivot_lift h hi hy).1
  have he' := (pivot_lift h hi hx).eq (y := y) (fun k hk ↦ by
    simp only [f,LinearMap.sum_apply] at he
    exact (sum_eq_zero_iff_of_nonneg (fun k _ ↦ show 0 ≤ position D k y from hfy.1 k)).mp
      he k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  simpa [hpy] using he'

/-- A single generic cost selects unit lifts and minimizes each row on
the entire corresponding unit fiber. -/
def Simultaneous (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (R : Finset κ) (p : τ → ι) (u : τ → Fin n → ℝ) (c : Form n) :=
  Generic D c ∧ Selected D I p u c ∧
    ∀ a ∈ R, ∀ t, Lower D I (centered F a) (p t) (centered F a (u t))

theorem simultaneous (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hR : Intersecting D F I R) (hp : ∀ t, p t ∈ I) (hp' : Injective p) :
    ∃ c u, Simultaneous D F I R p u c := by
  obtain ⟨c,hg,hc,hm⟩ := genericLifts h hR.totalFree
  obtain ⟨u,hu⟩ := selectLifts h hp hp' hc
  exact ⟨c,u,hg,hu,fun _ ha t ↦ hR.simultaneousAt h hx (hp t) (hu.1.lifts t)
    (hm _ (hp t) _ (hu.1.lifts t) (hu.2.2 t)) ha⟩

theorem simultaneousPrescribed (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hR : Intersecting D F I R) (hp : ∀ t, p t ∈ I) (hp' : Injective p)
    (o : τ) (hu : x ∈ Lifts D I (p o)) (ho : ∀ a ∈ R, Universal D I (centered F a) (p o)) :
    ∃ c u, Simultaneous D F I R p u c ∧ u o = x := by
  have hlo : Lower D I (total F R) (p o) (total F R x) := by
    intro y hy
    simp only [total,LinearMap.sum_apply]
    apply sum_le_sum
    intro a ha
    rw [universalLift (ho a ha) hu]
    exact ((universal_iff h (hp o) (hR.free a ha)).mp (ho a ha)).1 _ hy
  obtain ⟨c,hg,hc,hm,hfix⟩ := prescribeLift h hR.totalFree (hp o) hu hlo
  obtain ⟨u,hu'⟩ := selectLifts h hp hp' hc
  exact ⟨c,u,⟨hg,hu',fun _ ha t ↦ hR.simultaneousAt h hx (hp t) (hu'.1.lifts t)
    (hm _ (hp t) _ (hu'.1.lifts t) (hu'.2.2 t)) ha⟩,hfix _ (hu'.1.lifts o) (hu'.2.2 o)⟩

theorem missedAtMinimum (h : LocalData D F γ I) (hu : x ∈ Lifts D I i)
    (hl : Lower D I (centered F a) i (centered F a x))
    (hm : ¬ Universal D I (centered F a) i) : centered F a x = -1/3 := by
  obtain ⟨r,hr,rfl⟩ := hu
  refine (centered_lift h hr a).resolve_left (fun he ↦ hm ?_)
  intro q hq
  exact (centered_lift h hq a).resolve_right fun e ↦ by
    have := hl _ (lift_mem h hq)
    linarith

end GroupOptimization.TrimodularIP.Caps

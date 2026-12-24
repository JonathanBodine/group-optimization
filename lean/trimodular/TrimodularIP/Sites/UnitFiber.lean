import TrimodularIP.Sites.Minkowski

/-! # Claim 5.A, the vertices of the unit fibers -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

omit [Fintype ι] in
theorem fiber_open (hx : x ∈ fiber D I S) (hy : y ∈ fiber D I S)
    {t : ℝ} (ht : 0 < t) (hl : t • (realMat D *ᵥ y) ≤ realMat D *ᵥ x) :
    ∃ z ∈ fiber D I S, x ∈ openSegment ℝ y z := by
  let z := x - t • y + t • x
  refine ⟨z,⟨?_,?_⟩,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · unfold z
    rw [mulVec_add,mulVec_sub,mulVec_smul,mulVec_smul]
    exact add_nonneg (sub_nonneg.mpr hl) (smul_nonneg ht.le hx.1)
  · intro i hi
    simp [z,mulVec_add,mulVec_sub,mulVec_smul,hx.2 i hi,hy.2 i hi]
  · field_simp
    ring
  ext i
  simp [z]
  field_simp
  ring

theorem vertex_lift (h : LocalData D F γ I) (hi : i ∈ I)
    (hx : x ∈ (fiber D I {i}).extremePoints ℝ) :
    x ∈ Lifts D I i := by
  obtain ⟨k,r,w,hr,he,hb⟩ := rays_over h hx.1
  have hex : ∃ l, i ∈ footprint D I (r l) := by
    by_contra! hn
    have := hb i hi
    simp [hn,bit] at this
  obtain ⟨l,hl⟩ := hex
  have hr' : IsLift D I i (r l) :=
    ⟨(hr l).1,Subset.antisymm (hr l).2.2 (singleton_subset_iff.mpr hl)⟩
  have hle : w l • (realMat D *ᵥ realVec (r l)) ≤ realMat D *ᵥ x := by
    rw [← he,mulVec_sum,← mulVec_smul]
    exact single_le_sum (f := fun j ↦ realMat D *ᵥ (w j • realVec (r j))) (fun j _ ↦ by
      rw [mulVec_smul]
      exact smul_nonneg (hr j).2.1.le (hr j).1.nonneg) (mem_univ l)
  have hm := lift_mem h hr'
  obtain ⟨z,hz,ho⟩ := fiber_open hx.1 hm (hr l).2.1 hle
  exact ⟨r l,hr',hx.2 hm hz ho⟩

theorem lift_vertex (h : LocalData D F γ I) (hi : i ∈ I) (hr : IsLift D I i r) :
    realVec r ∈ (fiber D I {i}).extremePoints ℝ := by
  refine ⟨lift_mem h hr,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,_,he⟩
  have hn (t : ℝ) (ht : 0 < t) (u : Fin n → ℝ) (hu : u ∈ fiber D I {i}) :
      0 ≤ realMat D *ᵥ (t • u) := by
    rw [mulVec_smul];exact smul_nonneg ht.le hu.1
  obtain ⟨t,_,ht⟩ := ((positionRay_iff h.rows.rounding).mp hr.1).2.2.2
    _ _ (hn _ ha _ hx) (hn _ hb _ hy) he
  have e := congrArg (fun z ↦ (realMat D *ᵥ z) i) ht
  simp [mulVec_smul,hx.2 i hi,(lift_mem h hr).2 i hi,bit] at e
  rw [← e] at ht
  exact smul_right_injective _ ha.ne' ht

theorem unit_fiber_vertices (h : LocalData D F γ I) (hi : i ∈ I) :
    (fiber D I {i}).extremePoints ℝ = Lifts D I i := by
  ext y
  refine ⟨vertex_lift h hi,?_⟩
  rintro ⟨r,hr,rfl⟩
  exact lift_vertex h hi hr

end Projection
end GroupOptimization.TrimodularIP.Sites

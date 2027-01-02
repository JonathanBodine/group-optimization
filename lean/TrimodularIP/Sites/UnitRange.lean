import TrimodularIP.Sites.UnitMinimum

/-!
# The value of a universal hit on a full unit fiber (§7)

Constancy on lifts gives the minimum. A positive slope in the recession
cone gives all higher values on the same fiber.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites.Projection

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {P : Form n} {i : ι}

/-- A free form universally hitting a site has minimum 2/3 at every lift.
Its range is a singleton exactly when it vanishes on the recession cone.
Otherwise the range is the entire closed ray. -/
theorem unit_range (h : LocalData D F γ I) (hi : i ∈ I)
    (hf : Free D I P) (hu : Universal D I P i) :
    Lower D I P i (2/3) ∧
    ((∀ z ∈ fiber D I ∅, P z = 0) ∧ P '' fiber D I {i} = {2/3} ∨
     (∃ z ∈ fiber D I ∅, 0 < P z) ∧ P '' fiber D I {i} = Set.Ici (2/3)) := by
  have hl : Lower D I P i (2/3) := (lift_lower h hi hf).mpr fun r hr ↦ (hu r hr).ge
  obtain ⟨r,hr⟩ := lift_exists h hi
  have hx := lift_mem h hr
  refine ⟨hl,?_⟩
  by_cases hz : ∀ z ∈ fiber D I ∅, P z = 0
  · have hn : Free D I (-P) := fun z hzh ↦ by simp [hz z hzh]
    have hb : Lower D I (-P) i (-(2/3)) :=
      (lift_lower h hi hn).mpr fun a ha ↦ by simp [hu a ha]
    left
    refine ⟨hz,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,hx,hu r hr⟩)⟩
    rintro _ ⟨y,hy,rfl⟩
    have hb' := hb y hy
    rw [LinearMap.neg_apply,neg_le_neg_iff] at hb'
    exact Set.mem_singleton_iff.mpr (le_antisymm hb' (hl y hy))
  push Not at hz
  obtain ⟨z,hz,hn⟩ := hz
  have hp := lt_of_le_of_ne (hf z hz) (Ne.symm hn)
  right
  refine ⟨⟨z,hz,hp⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hl y hy
  intro a ha
  let t := (a - 2/3) / P z
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hp.le
  refine ⟨realVec r + t • z,⟨?_,?_⟩,?_⟩
  · rw [mulVec_add,mulVec_smul]
    exact add_nonneg hx.1 (smul_nonneg ht hz.1)
  · intro j hj
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hx.2 _ hj,hz.2 _ hj]
    simp [bit]
  rw [map_add,map_smul,smul_eq_mul,hu r hr,show t * P z = a - 2/3 from div_mul_cancel₀ _ hp.ne']
  ring

end GroupOptimization.TrimodularIP.Sites.Projection

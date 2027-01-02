import TrimodularIP.Toolkit.Coordinates

/-! # Sections through a prescribed coordinate basis, Lemma 2.1(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

variable (H : CoordBasis (inside V S) B)

def NormalLift (V : Submodule ℝ (ι → ℝ)) (S B : Set ι) (x y : ι → ℝ) :=
  y ∈ V ∧ hide S y = x ∧ ∀ i ∈ B, y i = 0

include H in
theorem lift_unique {z : ι → ℝ} (hy : NormalLift V S B x y)
    (hz : NormalLift V S B x z) : y = z := by
  apply sub_eq_zero.mp
  apply H.sep
  · refine ⟨V.sub_mem hy.1 hz.1,?_⟩
    change forget S (y-z) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hy.2.1.trans hz.2.1.symm)
  exact fun i hi ↦ sub_eq_zero.mpr ((hy.2.2 i hi).trans (hz.2.2 i hi).symm)

theorem normalize_lift (hy : y ∈ V) (he : hide S y = x) :
    NormalLift V S B x (y - realMat (coord H) *ᵥ (fun a ↦ y a.val)) := by
  let u := fun a : B ↦ y a.val
  have hu := coord_mem H u
  refine ⟨V.sub_mem hy hu.1,?_,fun i hi ↦ sub_eq_zero.mpr (at_coord H u ⟨i,hi⟩).symm⟩
  change forget S (y - _) = x
  rw [map_sub,LinearMap.mem_ker.mp hu.2,sub_zero]
  exact he

include H in
theorem linear_lift :
    ∃ L : (project V S) →ₗ[ℝ] V,
      ∀ x : project V S, NormalLift V S B x.val (L x).val := by
  have choose_lift (x : project V S) : ∃ y : V, NormalLift V S B x.val y.val := by
    obtain ⟨y,hy,he⟩ := mem_project.mp x.property
    have hh := normalize_lift H hy he
    exact ⟨⟨_,hh.1⟩,hh⟩
  choose f hf using choose_lift
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf⟩
  · intro x y
    apply Subtype.ext
    apply lift_unique H (hf _)
    refine ⟨(f x + f y).property,?_,fun i hi ↦ ?_⟩
    · change forget S ((f x).val + (f y).val) = x.val + y.val
      exact (map_add (forget S) _ _).trans (congrArg₂ (· + ·) (hf x).2.1 (hf y).2.1)
    · change (f x).val i + (f y).val i = 0
      rw [(hf x).2.2 i hi,(hf y).2.2 i hi,add_zero]
  · intro t x
    change f (t • x) = t • f x
    apply Subtype.ext
    apply lift_unique H (hf _)
    refine ⟨(t • f x).property,?_,fun i hi ↦ ?_⟩
    · change forget S (t • (f x).val) = t • x.val
      exact (map_smul (forget S) _ _).trans (congrArg (t • ·) (hf x).2.1)
    · change t * (f x).val i = 0
      rw [(hf x).2.2 i hi,mul_zero]

include H in
theorem section_preserves (hv : UnitSpace V) :
    ∃ L : (project V S) →ₗ[ℝ] V,
      (∀ x : project V S, hide S (L x).val = x.val ∧ ∀ i ∈ B, (L x).val i = 0) ∧
      (∀ q : ι → ℤ, ∀ hq : realVec q ∈ project V S,
        ∃ r : ι → ℤ, (L ⟨realVec q,hq⟩).val = realVec r) ∧
      (∀ q : ι → ℤ, ∀ hq : Circuit (project V S) q,
        ∃ r, Circuit V r ∧ (L ⟨realVec q,hq.elementary.mem⟩).val = realVec r) := by
  obtain ⟨L,hL⟩ := linear_lift H
  refine ⟨L,fun x ↦ (hL x).2,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,hr'⟩ := latticeLift hv hq
    have hh : hide S (realVec r) = realVec q := by rw [hide_realVec,hr']
    refine ⟨r - coord H *ᵥ (fun i ↦ r i.val),?_⟩
    rw [lift_unique H (hL _) (normalize_lift H hr hh)]
    rw [show (fun a : B ↦ realVec r a.val) = realVec (fun a : B ↦ r a.val) from rfl,
      real_product]
    ext i
    simp
  intro q hq
  have hl := hL ⟨realVec q,hq.elementary.mem⟩
  obtain ⟨r,hr,he,hc⟩ := conformalLift hv hq hl.1 hl.2.1
  refine ⟨r,hr,lift_unique H hl ⟨hr.elementary.mem,?_,?_⟩⟩
  · rw [hide_realVec,he]
  exact fun i hi ↦ (hc i).1 (hl.2.2 i hi)

end GroupOptimization.TrimodularIP.Toolkit

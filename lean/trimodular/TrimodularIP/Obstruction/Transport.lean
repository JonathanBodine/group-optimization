import TrimodularIP.Obstruction.ContractRays

/-! # Real coordinates, the projected cone and unit lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable {s : ℕ} {B : Matrix (Fin n) (Fin s) ℤ} {A : Matrix (Fin s) (Fin n) ℤ}
  {σ : ι → ι} {t v : Fin s → ℤ}

namespace Contract
variable (c : Contract D F e B A σ)
include c

omit c [Fintype ι] in
theorem eval_real (t : Fin s → ℝ) (i : ι) :
    (realMat (D.submatrix σ id * B) *ᵥ t) i = (realMat D *ᵥ (realMat B *ᵥ t)) (σ i) := by
  rw [mulVec_mulVec,← realMat_product]
  rfl

omit [Fintype ι] in
theorem project_real (x : Fin n → ℝ) (i : ι) :
    (realMat (D.submatrix σ id * B) *ᵥ (realMat A *ᵥ x)) i = (realMat D *ᵥ x) (σ i) := by
  have hm : (D.submatrix σ id * B) * A = D.submatrix σ id := by
    ext i j
    have hh := c.project (Pi.single j 1) i
    rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hh
    exact hh
  rw [mulVec_mulVec,← realMat_product,hm]
  rfl

theorem residual_real (h : MassRows D F γ) (hr : PositionRay D e) (x : Fin n → ℝ) :
    ∃ t : ℝ, realMat B *ᵥ (realMat A *ᵥ x) = x + t • realVec e := by
  obtain ⟨i,hi,_⟩ := c.zero
  have hp := pivot_ray h hr (i := i) (by rw [position_apply,← realVec_mulVec];simp [hi])
  let y := realMat B *ᵥ (realMat A *ᵥ x) - x
  refine ⟨position D i y,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  apply hp.eq
  intro j hj
  rw [position_apply,← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at hj
  have hh := c.project_real x j
  rw [eval_real,c.fixed j hj] at hh
  rw [position_apply,mulVec_sub,Pi.sub_apply,hh,sub_self]

omit [Fintype ι] in
theorem project_cone (hx : 0 ≤ realMat D *ᵥ x) :
    0 ≤ realMat (D.submatrix σ id * B) *ᵥ (realMat A *ᵥ x) := fun i ↦ by
  rw [c.project_real]
  exact hx _

omit [Fintype ι] in
theorem project_over (he : realVec e ∈ Projection.kernel D I) {w : ι → ℝ}
    (hx : Over D I x w) : Over (D.submatrix σ id * B) I (realMat A *ᵥ x) w := fun i hi ↦ by
  rw [c.project_real,c.site he hi,hx i hi]

omit [Fintype ι] in
theorem project_fiber (he : realVec e ∈ Projection.kernel D I) (hx : x ∈ fiber D I S) :
    realMat A *ᵥ x ∈ fiber (D.submatrix σ id * B) I S :=
  ⟨c.project_cone hx.1,c.project_over he hx.2⟩


theorem lift_back (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I) {t : Fin s → ℝ}
    (ht : t ∈ Lifts (D.submatrix σ id * B) I i) :
    ∃ x ∈ Lifts D I i, realMat A *ᵥ x = t := by
  obtain ⟨t,ht,rfl⟩ := ht
  obtain ⟨r,hp,rfl⟩ := c.pull h hr he ht.1 (i := i) (by rw [ht.2];simp)
  exact ⟨realVec r,⟨r,⟨hp,(c.footprint_eq he _).symm.trans ht.2⟩,rfl⟩,
    (realVec_mulVec _ _).symm⟩

theorem lift_forward (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I)
    (ha : ∀ r, IsLift D I i r → Disjoint (support (D *ᵥ r)) (support (D *ᵥ e)))
    (hx : x ∈ Lifts D I i) : realMat A *ᵥ x ∈ Lifts (D.submatrix σ id * B) I i := by
  obtain ⟨r,hv,rfl⟩ := hx
  have hi := mem_footprint.mp (show i ∈ footprint D I r by rw [hv.2];simp)
  have hm := c.mass h he ⟨i,hi.1⟩
  let D' := D.submatrix σ id * B
  have hn : 0 ≤ D' *ᵥ (A *ᵥ r) := fun j ↦ by unfold D';rw [c.project];exact hv.1.2 _
  obtain ⟨t,ht,hti,hle⟩ := peel hm hn (i := i) (by rw [c.project,c.site he hi.1];exact hi.2)
  have hit := mem_footprint.mpr ⟨hi.1,show (D' *ᵥ t) i ≠ 0 from ne_of_eq_of_ne hti one_ne_zero⟩
  obtain ⟨u,hu,rfl⟩ := c.pull h hr he ht hit
  have hs : IsLift D I i u := by
    refine ⟨hu,Subset.antisymm ?_ (singleton_subset_iff.mpr ((c.footprint_eq he u) ▸ hit))⟩
    rw [← hv.2]
    intro j hj
    obtain ⟨hj,hh⟩ := mem_footprint.mp hj
    have hh' := hle j
    rw [c.project,c.project,c.site he hj] at hh'
    exact mem_footprint.mpr ⟨hj,ne_of_gt ((lt_of_le_of_ne (hu.2 j) (Ne.symm hh)).trans_le hh')⟩
  have hd := ha u hs
  have hne : u = r := by
    refine rigid h.rows hv.1 ((hv.1.binary h.rows.tu i).resolve_left hi.2) ?_ (fun j hj ↦ ?_)
    · rwa [c.project,c.site he hi.1] at hti
    by_cases hzero : (D *ᵥ e) j = 0
    · have := hle j
      rw [c.project,c.project,c.fixed j hzero,hj] at this
      exact le_antisymm this (hu.2 j)
    exact not_ne_iff.mp (fun hne ↦ Set.disjoint_left.mp hd hne hzero)
  subst u
  exact ⟨_,⟨ht,(c.footprint_eq he _).trans hv.2⟩,realVec_mulVec _ _⟩

end Contract
end GroupOptimization.TrimodularIP.Obstruction

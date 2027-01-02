import TrimodularIP.Obstruction.Contract

/-! # Site hypotheses descend through a contraction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

theorem peel (h : MassRows D F γ) (hr : 0 ≤ D *ᵥ r) (hi : (D *ᵥ r) i ≠ 0) :
    ∃ u, PositionRay D u ∧ (D *ᵥ u) i = 1 ∧ D *ᵥ u ≤ D *ᵥ r := by
  have hx : ConePoint (columns D) (D *ᵥ r) := ⟨⟨realVec r,(realVec_mulVec D r).symm⟩,hr⟩
  obtain ⟨q,hq,hn,hqi,hs⟩ := ConePoint.peel_at (UnitSpace.of_columns h.tu) hx hi
  obtain ⟨u,rfl⟩ := h.rounding.lift hq.elementary.mem
  exact ⟨u,⟨hq,hn⟩,hqi,sub_nonneg.mp hs.2⟩

variable {s : ℕ} {B : Matrix (Fin n) (Fin s) ℤ} {A : Matrix (Fin s) (Fin n) ℤ}
  {σ : ι → ι} {t v : Fin s → ℤ}

namespace Contract
variable (c : Contract D F e B A σ)
include c

omit c [Fintype ι] in
theorem eval (t : Fin s → ℤ) (i : ι) :
    ((D.submatrix σ id * B) *ᵥ t) i = (D *ᵥ (B *ᵥ t)) (σ i) := by
  rw [← mulVec_mulVec]
  rfl

omit [Fintype ι] in
theorem project (r : Fin n → ℤ) (i : ι) :
    ((D.submatrix σ id * B) *ᵥ (A *ᵥ r)) i = (D *ᵥ r) (σ i) := by
  obtain ⟨t,ht⟩ := c.residual r
  rw [eval,ht,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,c.kept,smul_zero,add_zero]



omit [Fintype ι] in
theorem site (he : realVec e ∈ Projection.kernel D I) (hi : i ∈ I) : σ i = i := by
  apply c.fixed
  have hh := mem_kernel.mp he i hi
  simpa only [← realVec_mulVec,realVec_apply,Int.cast_eq_zero] using hh

theorem character (h : LocalData D F γ I) (he : realVec e ∈ Projection.kernel D I)
    (t : Fin s → ℤ) :
    (3:ℤ) ∣ (∑ i ∈ I, ((D.submatrix σ id * B) *ᵥ t) i) - (γ ᵥ* B) ⬝ᵥ t := by
  rw [← dotProduct_mulVec]
  convert h.character (B *ᵥ t) using 2
  exact sum_congr rfl fun i hi ↦ by rw [eval,c.site he hi]

theorem mass (h : LocalData D F γ I) (he : realVec e ∈ Projection.kernel D I)
    (hn : I.Nonempty) :
    MassRows (D.submatrix σ id * B) (F * realMat B) (γ ᵥ* B) := by
  refine ⟨h.rows.loose,c.identity,?_,Face.residue h.rows.rounding _,?_⟩
  · apply c.bound.select
    rintro (i|j)
    · refine ⟨.inl (σ i),1,abs_one,fun k ↦ ?_⟩
      rw [one_mul,stacked,stacked,fromRows_mul,← realMat_product]
      rfl
    exact ⟨.inr j,1,abs_one,fun k ↦ by rw [one_mul,stacked,stacked,fromRows_mul];rfl⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨r,hr⟩ := lift_exists h hi
  have ht := c.character h he (A *ᵥ r)
  have hh := Projection.height h hr.1
  rw [hr.2,card_singleton,Nat.cast_one] at hh
  have hv : (∑ j ∈ I, ((D.submatrix σ id * B) *ᵥ (A *ᵥ r)) j) = 1 := by
    rw [← hh]
    exact sum_congr rfl fun j hj ↦ by rw [c.project,c.site he hj]
  rw [hv] at ht
  by_contra! hzero
  have : (3:ℤ) ∣ (γ ᵥ* B) ⬝ᵥ (A *ᵥ r) :=
    dvd_sum (fun j _ ↦ dvd_mul_of_dvd_left (hzero _) _)
  omega


theorem data (h : LocalData D F γ I) (he : realVec e ∈ Projection.kernel D I)
    (hn : I.Nonempty) :
    LocalData (D.submatrix σ id * B) (F * realMat B) (γ ᵥ* B) I := by
  have hm := c.mass h he hn
  refine ⟨hm,?_,c.character h he⟩
  intro i hi
  obtain ⟨r,hr,hi',hj⟩ := h.lifts i hi
  have ht : 0 ≤ (D.submatrix σ id * B) *ᵥ (A *ᵥ r) := fun l ↦ by
    rw [c.project]
    exact hr.2 _
  obtain ⟨t,hp,he',ha⟩ := peel hm ht (i := i) (by rw [c.project,c.site he hi,hi'];decide)
  refine ⟨t,hp,he',fun j hj' hne ↦ le_antisymm ?_ (hp.2 _)⟩
  exact (ha j).trans_eq (by rw [c.project,c.site he hj',hj _ hj' hne])

omit [Fintype ι] in
theorem footprint_eq (he : realVec e ∈ Projection.kernel D I) (r : Fin n → ℤ) :
    footprint (D.submatrix σ id * B) I (A *ᵥ r) = footprint D I r := by
  ext i
  simp only [mem_footprint,c.project]
  exact and_congr_right fun hi ↦ by rw [c.site he hi]

end Contract
end GroupOptimization.TrimodularIP.Obstruction

import TrimodularIP.Positive.Slab

/-!
# Physical coordinates (§5, sub:origin)

The affine map y₀ + Bx realizes the residue-two lattice. Its pullback
of the original slab has integral affine rows and full-order minors
bounded by three. The vertex chart of §3 can therefore be applied.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

open PrimeBasis

/-- Every original reading is an integer on the physical lattice. -/
theorem integral_read (hM : MassRows D F γ) {r : Fin n → ℤ} (hr : TargetResidue γ r)
    (i : ι ⊕ κ) : ∃ a : ℤ, read D F (realVec r) i = a := by
  rcases i with i|i
  · rw [read_old,← realVec_mulVec]
    exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := hM.gain_eq r i
  obtain ⟨b,hb⟩ := hr
  refine ⟨1+b+t,?_⟩
  unfold gain at ht
  rw [read_loose]
  have hb' : ((γ ⬝ᵥ r:ℤ):ℝ) - 2 = 3 * (b:ℝ) := by exact_mod_cast hb
  push_cast at *
  linarith

theorem integral_slope (hM : MassRows D F γ) {r : Fin n → ℤ} (hr : (3:ℤ) ∣ γ ⬝ᵥ r)
    (i : ι ⊕ κ) : ∃ a : ℤ, (stacked D F *ᵥ realVec r) i = a := by
  rcases i with i|i
  · change ∃ a : ℤ, (realMat D *ᵥ realVec r) i = a
    rw [← realVec_mulVec]
    exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := hM.gain_eq r i
  obtain ⟨b,hb⟩ := hr
  refine ⟨b+t,?_⟩
  change (F *ᵥ realVec r) i = _
  rw [gain,hb] at ht
  push_cast at *
  linarith

structure Physical (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (X : UnitBox (ι ⊕ κ) n) (B : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin n → ℤ) : Prop where
  det : B.det = 3
  origin : TargetResidue γ r
  kills : ∀ x, (3:ℤ) ∣ γ ⬝ᵥ (B *ᵥ x)
  slopes : realMat X.Q = stacked D F * realMat B
  constants : ∀ i, (X.a i:ℝ) = read D F (realVec r) i
  free : X.fixed = ∅

theorem physical_exists (hM : MassRows D F γ) :
    ∃ X B r, Physical D F γ X B r := by
  obtain ⟨i,hi⟩ := hM.nonzero
  obtain ⟨a,ha,_,he⟩ := normalize (Or.inr rfl : (3:ℤ) = 2 ∨ (3:ℤ) = 3) hi
  let B := W 3 a i
  have hk (x) : (3:ℤ) ∣ γ ⬝ᵥ (B *ᵥ x) := (he _).mp ((image_W ha _).mp ⟨x,rfl⟩)
  have hy : ∃ r, TargetResidue γ r := by
    by_cases h : (3:ℤ) ∣ γ i - 2
    · exact ⟨Pi.single i 1,by rw [TargetResidue,dotProduct_single_one];exact h⟩
    refine ⟨Pi.single i (-1),?_⟩
    rw [TargetResidue,dotProduct_single,mul_neg_one]
    omega
  obtain ⟨r,hr⟩ := hy
  choose b hb using integral_read hM hr
  have hQ (i) (j) : ∃ z : ℤ, (stacked D F * realMat B) i j = z := by
    have h := integral_slope hM (hk (Pi.single j 1)) i
    rw [mulVec_single_one] at h
    exact h
  choose Q hQ' using hQ
  exact ⟨⟨of Q,b,∅⟩, B,r,det_W ha,hr,hk,by ext i j; exact (hQ' i j).symm,
    fun i ↦ (hb i).symm,rfl⟩

namespace Physical

variable {X : UnitBox (ι ⊕ κ) n} {B : Matrix (Fin n) (Fin n) ℤ}
  {r : Fin n → ℤ} (p : Physical D F γ X B r)
include p

theorem unit : IsUnit (realMat B).det := det_isUnit (by rw [p.det];norm_num)

theorem minor (hM : MassRows D F γ) : FullMinorBound (realMat X.Q) 3 := by
  intro f
  have e : (stacked D F * realMat B).submatrix f id =
      (stacked D F).submatrix f id * realMat B := by
    rw [submatrix_mul _ _ f id id bijective_id]
    rfl
  rw [p.slopes,e,det_mul,abs_mul,realMat_det,p.det]
  norm_num
  linarith [hM.minors n f id]

theorem slack (x) (i) :
    X.slack x i = read D F (realVec r + realMat B *ᵥ x) i := by
  rw [UnitBox.slack,p.constants,p.slopes,read_add,mulVec_mulVec]

theorem feasible (x) : X.Feasible x ↔ InQ3 D F (realVec r + realMat B *ᵥ x) := by
  simp [UnitBox.Feasible,p.free,slab,p.slack]

theorem vertex (hv : Vertex D F v) :
    ∃ x, X.Vertex x ∧ realVec r + realMat B *ᵥ x = v := by
  let x := (realMat B)⁻¹ *ᵥ (v - realVec r)
  have he : realVec r + realMat B *ᵥ x = v := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ p.unit,one_mulVec]
    abel
  refine ⟨x,⟨(p.feasible x).mpr (he.symm ▸ hv.1),?_⟩,he⟩
  intro d hd hd'
  rw [p.feasible,mulVec_add,← add_assoc,he] at hd
  rw [p.feasible,mulVec_sub,← add_sub_assoc,he] at hd'
  apply mulVec_injective_of_det_ne_zero p.unit.ne_zero
  rw [hv.2 _ hd hd',mulVec_zero]

theorem target {x : Fin n → ℝ} (he : realVec r + realMat B *ᵥ x = v)
    (hx : IntegralPoint x) : ∃ u : Fin n → ℤ, realVec u = v ∧ TargetResidue γ u := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨r + B *ᵥ u,by rw [realVecAdd,realVec_mulVec,he],?_⟩
  have h := p.origin
  have h' := p.kills u
  unfold TargetResidue at *
  rw [dotProduct_add]
  omega

end Physical
end GroupOptimization.TrimodularIP.Positive

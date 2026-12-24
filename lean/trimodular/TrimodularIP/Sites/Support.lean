import TrimodularIP.Rounding.Rays
import GroupOptimization.Circuits.Pivot

/-!
# Section 5, support faces

The ray test uses the maximal minor with one row replaced by a loose
row. It can be applied on the original support face, before choosing
any new coordinates. All values of F below have the original signs.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

/-- The threefold residue identity on all lattice vectors. -/
theorem residue_eval (h : RoundingRows D F γ) (r : Fin n → ℤ) (i : κ) :
    ∃ k : ℤ, 3 * (F *ᵥ realVec r) i = (γ ⬝ᵥ r : ℤ) + 3 * (k : ℝ) := by
  choose z hz using h.residue i
  refine ⟨z ⬝ᵥ r, ?_⟩
  simp only [mulVec, dotProduct, realVec_apply, Int.cast_sum, Int.cast_mul,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc, hz]
  ring

variable [Fintype ι]

/-- Lemma 5.2, the loose-row bound for a primitive extreme ray. -/
theorem ray_loose_bound (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {r : Fin n → ℤ} (hr : PositionRay D r) (i : κ) :
    |(F *ᵥ realVec r) i| ≤ 1 := by
  have hf : Full D := mulVec_injective_iff.mp h.injective
  obtain ⟨j, hj⟩ := exists_coord hr.1.elementary.ne
  obtain ⟨f, k, hd, hfk, hz⟩ := adapted hf hr.1.elementary hj
  let B := (realMat D).submatrix f id
  have hb : B *ᵥ realVec r = Pi.single k 1 := by
    ext l
    change (realMat D *ᵥ realVec r) (f l) = _
    rw [← realVec_mulVec]
    by_cases hl : l = k
    · subst l
      have hone := (hr.binary htu j).resolve_left (by intro he; simp [he] at hj)
      simp [hfk, hone]
    · rw [hz l hl, Pi.single_eq_of_ne hl]
  have ha : B.det • realVec r = B.adjugate.col k := by
    have he := congrArg B.adjugate.mulVec hb
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single_one] at he
    exact he
  have he : (B.updateRow k (F i)).det = B.det * (F *ᵥ realVec r) i := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    change B.adjugate.col k ⬝ᵥ F i = B.det * (F i ⬝ᵥ realVec r)
    rw [← ha, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  let g : Fin n → ι ⊕ κ := Function.update (Sum.inl ∘ f) k (.inr i)
  have hg : ((realMat D).fromRows F).submatrix g id = B.updateRow k (F i) := by
    ext a b
    by_cases h' : a = k <;> simp [B, g, h']
  have hge : 1 ≤ |B.det| := by
    rw [show B.det = _ from (cast_orderedDet D f).symm]
    exact_mod_cast (show 1 ≤ |orderedDet D f| from Int.add_one_le_of_lt (abs_pos.mpr hd))
  have hu := h.minor g
  rw [hg, he, abs_mul] at hu
  exact (le_mul_of_one_le_left (abs_nonneg _) hge).trans hu

/-- A ray of residue two itself solves the slab problem. -/
theorem target_ray_in_box (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {r : Fin n → ℤ} (hr : PositionRay D r) (ht : TargetResidue γ r) :
    InQ3 D F (realVec r) := by
  constructor
  · intro i
    rw [← realVec_mulVec]
    rcases hr.binary htu i with hi | hi <;> simp [hi]
  · intro i
    obtain ⟨z, hz⟩ := residue_eval h r i
    obtain ⟨k, hk⟩ := ht
    have hkr : (γ ⬝ᵥ r : ℤ) - (2 : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
    have hb := abs_le.mp (ray_loose_bound h htu hr i)
    have hrange : -(1 : ℝ) ≤ ((k + z : ℤ) : ℝ) ∧ ((k + z : ℤ) : ℝ) ≤ 0 := by
      have ha : -(2 : ℝ) < ((k + z : ℤ) : ℝ) ∧ ((k + z : ℤ) : ℝ) < 1 := by
        push_cast
        constructor <;> linarith
      have hb' : -(2 : ℤ) < k + z ∧ k + z < 1 := by exact_mod_cast ha
      exact_mod_cast (show -(1 : ℤ) ≤ k + z ∧ k + z ≤ 0 by omega)
    push_cast at hrange
    constructor <;> linarith

/-- Lemma 5.2 in the original coordinates. Inactive positions remain
zero. Every active position has a positive integral value, the loose
rows retain their bound, and there is no target ray on the face. -/
theorem support_face (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {v : Fin n → ℤ} (hv : 0 ≤ realMat D *ᵥ realVec v)
    (hb : ∀ i, |(stacked D F *ᵥ realVec v) i| ≤ 13)
    (hex : ∀ w : Fin n → ℤ, OnSupportFace D (realVec v) (realVec w) →
      InQ3 D F (realVec w) → ¬ TargetResidue γ w) :
    (∀ i, (D *ᵥ v) i = 0 ∨ (1 ≤ (D *ᵥ v) i ∧ (D *ᵥ v) i ≤ 13)) ∧
    (∀ i, |(F *ᵥ realVec v) i| ≤ 13) ∧
    (∀ r, PositionRay D r → OnSupportFace D (realVec v) (realVec r) →
      ¬ TargetResidue γ r) := by
  refine ⟨fun i ↦ ?_, fun i ↦ hb (.inr i), fun r hr hf ht ↦
    hex r hf (target_ray_in_box h htu hr ht) ht⟩
  have hu : (realMat D *ᵥ realVec v) i ≤ 13 := (abs_le.mp (hb (.inl i))).2
  have hl : (0 : ℝ) ≤ (realMat D *ᵥ realVec v) i := hv i
  rw [← realVec_mulVec, realVec_apply] at hu hl
  have h1 : (D *ᵥ v) i ≤ 13 := by exact_mod_cast hu
  have h0 : 0 ≤ (D *ᵥ v) i := by exact_mod_cast hl
  omega

end GroupOptimization.TrimodularIP.Sites

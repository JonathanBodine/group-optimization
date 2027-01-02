import TrimodularIP.Sites.ShiftRows

/-! # Claim 6.D, shifting along a recession ray

The chart retains a site equivalence, the projection, the exact
coefficients and signed slack values of all positive-budget cancellations,
and unit minima of forms constant on the line of the shift.
-/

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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

omit [Fintype κ] in
theorem recession_vertex (h : LocalData D F γ I) (hr : PositionRay D r)
    {j : κ} (hj : centered F j (realVec r) = 1) :
    Vertex D F ((1/3:ℝ) • realVec r) := by
  change -(F *ᵥ realVec r) j = 1 at hj
  constructor
  · constructor
    · intro i
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply]
      rcases hr.binary h.rows.tu i with he|he <;> norm_num [he]
    intro k
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith [abs_le.mp (h.rows.loose_le hr k)]
  intro y hy hy'
  have hs : support (realMat D *ᵥ y) ⊆ support (realVec (D *ᵥ r)) := by
    intro i hi
    change realVec (D *ᵥ r) i ≠ 0
    intro hz
    have hl := (hy.1 i).1
    have hu := (hy'.1 i).1
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,← realVec_mulVec,hz,smul_zero] at hl
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,← realVec_mulVec,hz,smul_zero] at hu
    exact hi (by linarith : (realMat D *ᵥ y) i = 0)
  obtain ⟨t,ht⟩ := hr.1.elementary.line (show realMat D *ᵥ y ∈ columns D from ⟨y,rfl⟩) hs
  have he : y = t • realVec r := h.rows.rounding.injective (by
    rw [mulVec_smul,← realVec_mulVec,ht])
  subst y
  have hl := (hy.2 j).1
  have hu := (hy'.2 j).1
  simp only [mulVec_add,mulVec_sub,mulVec_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at hl hu
  have ht' : (F *ᵥ realVec r) j = -1 := by linarith
  rw [ht'] at hl hu
  rw [show t = 0 by linarith,zero_smul]

def thirdStep (r : Fin n → ℤ) := (1/3:ℝ) • realVec r

theorem shift (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hr : PositionRay D r) (he : realVec r ∈ kernel D I)
    {j : κ} (hj : centered F j (realVec r) = 1) :
    Vertex D F (thirdStep r) ∧ wt D I (thirdStep r) = 0 ∧
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
      (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ)
      (γ' : Fin n → ℤ) (I' : Finset ι') (s : SitesMap D F D' F' (thirdStep r) I I')
      (h' : LocalData D' F' γ' I'), Excludes D' F' γ' ∧
      ∀ μ, Global h μ → ∃ x, s.point x = μ ∧ Global h' x ∧ wt D' I' x = wt D I μ := by
  have hv := recession_vertex h hr hj
  have hw : wt D I (thirdStep r) = 0 := by
    rw [thirdStep,map_smul,wt_eval,sum_eq_zero (mem_kernel.mp he),smul_zero]
  exact ⟨hv,hw,shift_data h hex hv hw⟩

namespace SitesMap

variable (s : SitesMap D F D' F' (thirdStep r) I I')
include s

theorem shift_position (i : ι) :
    (position D i (realVec r) = 0 → ∃ j : ι', ∀ y, position D' j y = position D i (s.L y)) ∧
    (position D i (realVec r) = 1 → ∃ j : κ', ∀ y, centered F' j y = -position D i (s.L y)) := by
  constructor
  · exact fun hi ↦ s.position_zero i (by simp [thirdStep,hi])
  exact fun hi ↦ s.position_third i (by simp [thirdStep,hi])

theorem shift_centered (j : κ) :
    (centered F j (realVec r) = 1 → ∃ i : ι', ∀ y, position D' i y = -centered F j (s.L y)) ∧
    (centered F j (realVec r) = -1 → ∃ i : κ', ∀ y, centered F' i y = -centered F j (s.L y)) ∧
    (centered F j (realVec r) = 0 → ∃ i : κ', (∀ y, centered F' i y = centered F j (s.L y)) ∧
      (Free D I (centered F j) ↔ Free D' I' (centered F' i))) := by
  refine ⟨fun hj ↦ s.centered_third j (by simp [thirdStep,hj]),
    fun hj ↦ s.centered_negative j (by norm_num [thirdStep,hj]),fun hj ↦ ?_⟩
  have hz : centered F j (thirdStep r) = 0 := by simp [thirdStep,hj]
  obtain ⟨i,hi⟩ := s.centered_zero j hz
  exact ⟨i,hi,s.free hz hi⟩

theorem shift_minimum (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    {P' : Form n} (hz : P (realVec r) = 0) (he : ∀ z, P' z = P (s.L z)) (i : I) {a : ℝ}
    (hm : UnitMin D I P i.val a) : UnitMin D' I' P' (s.e i).val a :=
  s.unit_min h h' (by simp [thirdStep,hz]) he i hm

end SitesMap

end Projection
end GroupOptimization.TrimodularIP.Sites

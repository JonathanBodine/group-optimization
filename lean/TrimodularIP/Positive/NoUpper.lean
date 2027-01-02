import TrimodularIP.Positive.Certificate

/-!
# A surviving height-three ray eliminates all upper multipliers
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {q : Fin n → ℤ} {b : ι ⊕ κ → ℤ}

theorem Certificate.no_two (h : Certificate D F j v S b) (hm : MassRows D F γ)
    (hq : PositionRay D q) (ho : On D S (realVec q)) : gain F j (realVec q) ≠ 2 := by
  intro he
  obtain ⟨t,ht⟩ := hm.gain_eq q j
  rw [he] at ht
  have h₂ : 2 = γ ⬝ᵥ q + 3 * t := by exact_mod_cast ht
  have hr : TargetResidue γ q := by unfold TargetResidue; omega
  linarith [h.upper ho (hm.target_in_box hq hr)]

omit [Fintype κ] in
theorem third_read (hm : MassRows D F γ) (hq : PositionRay D q)
    (i : ι ⊕ κ) :
    0 ≤ read D F ((1/3:ℝ) • realVec q) i ∧ read D F ((1/3:ℝ) • realVec q) i < 1 := by
  rcases i with i|i
  · rw [read_old,mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec]
    rcases hq.binary hm.tu i with he|he <;> norm_num [he]
  rw [read_loose,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith [abs_le.mp (hm.loose_le hq i)]

theorem Certificate.no_upper (h : Certificate D F j v S b) (hm : MassRows D F γ)
    (hq : PositionRay D q) (ho : On D S (realVec q)) (hg : gain F j (realVec q) = 3)
    (i : ι ⊕ κ) (hi : read D F v i = 1) : b i = 0 := by
  let x := (1/3:ℝ) • realVec q
  have hx : InQ3 D F x := slab.mpr fun k ↦
    ⟨(third_read hm hq k).1,(third_read hm hq k).2.le⟩
  have he : pay b (T D F v (x-v)) = 0 := by
    change realVec b ⬝ᵥ _ = 0
    unfold x
    rw [sub_eq_add_neg,map_add,dotProduct_add,h.origin,map_smul,dotProduct_smul,
      h.eval _ ho,hg,smul_eq_mul]
    norm_num
  have ht := dot_zero h.nonneg (T_slab hx) he i
  apply ht.resolve_right
  have hr : read D F x i < 1 := (third_read hm hq i).2
  have hv : (stacked D F *ᵥ (x-v)) i = read D F x i - read D F v i := by
    simp [read,mulVec_sub]
  rw [T_eval,hv,hi,show inward 1 = -1 by norm_num [inward]]
  linarith

/-- The centered rows in a triple are counted with multiplicity. -/
def lower (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (b : ι ⊕ κ → ℤ) (i : κ) : ℤ :=
  if read D F v (.inr i) = 0 then b (.inr i) else 0

theorem tight_split (hu : ∀ i, read D F v i = 1 → b i = 0) (x : Fin n → ℝ) :
    realVec b ⬝ᵥ T D F v x =
      (∑ i, if (realMat D *ᵥ v) i = 0 then realVec b (.inl i) * (realMat D *ᵥ x) i else 0) +
      realVec (lower D F v b) ⬝ᵥ (F *ᵥ x) := by
  rw [dotProduct,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    by_cases hi : (realMat D *ᵥ v) i = 0
    · rw [T_old hi,ite_eq_left hi]
    by_cases hh : (realMat D *ᵥ v) i = 1
    · simp [hi,hu (.inl i) (by simpa using hh)]
    simp [T_eval,hi,hh,inward]
  apply sum_congr rfl
  intro i _
  rw [T_eval,realVec_apply,realVec_apply,lower]
  by_cases hi : read D F v (.inr i) = 0
  · rw [ite_eq_left hi,hi,show inward 0 = 1 by simp [inward],one_mul]; rfl
  rw [ite_eq_right hi,Int.cast_zero,zero_mul]
  by_cases hh : read D F v (.inr i) = 1
  · rw [hu _ hh,Int.cast_zero,zero_mul]
  rw [show inward (read D F v (.inr i)) = 0 by rw [inward,ite_eq_right hi,ite_eq_right hh],zero_mul,mul_zero]

end GroupOptimization.TrimodularIP.Positive

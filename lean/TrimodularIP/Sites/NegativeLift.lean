import TrimodularIP.Sites.Patterns

/-! # Negative unit lifts and the lower-position part of a test -/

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
theorem neg_target (h : LocalData D F γ I) (hw : ∑ i ∈ I, (D *ᵥ r) i = 1) :
    TargetResidue γ (-r) := by
  have := h.character r
  rw [TargetResidue,dotProduct_neg]
  omega

omit [Fintype κ] in
theorem neg_reading (hm : MassRows D F γ) (hr : PositionRay D r)
    (ht : TargetResidue γ (-r)) (j : κ) :
    0 ≤ Positive.read D F (realVec (-r)) (.inr j) ∧
    Positive.read D F (realVec (-r)) (.inr j) ≤ 1 := by
  obtain ⟨k,hk⟩ := integral_read hm ht (.inr j)
  have hb := abs_le.mp (ray_loose_bound hm.rounding hm.tu hr j)
  rw [hk]
  rw [read_loose,show realVec (-r) = -realVec r by ext; simp,mulVec_neg,Pi.neg_apply] at hk
  have he : (-1:ℝ) < k ∧ (k:ℝ) < 2 := by constructor <;> linarith
  have he' : (-1:ℤ) < k ∧ k < 2 := by exact_mod_cast he
  exact_mod_cast (show 0 ≤ k ∧ k ≤ 1 by omega)

theorem neg_range (hm : MassRows D F γ) (hr : PositionRay D r)
    (ht : TargetResidue γ (-r)) (a : Index ι κ) :
    -1 ≤ slack D F (atom a) (realVec (-r)) ∧ slack D F (atom a) (realVec (-r)) ≤ 2 := by
  rcases a with ⟨i|j,b⟩
  · rw [slack_atom,read_old,← realVec_mulVec,mulVec_neg]
    simp only [realVec_apply,Pi.neg_apply]
    rcases hr.binary hm.tu i with e|e <;> cases b <;> norm_num [e]
  rw [slack_atom]
  have he := neg_reading hm hr ht j
  split <;> constructor <;> linarith

def lowerPart (q : Index ι κ → ℤ) (i : ι) : ℤ := q (.inl i,false)

omit [Fintype ι] [Fintype κ] in
theorem lower_nn (hq : 0 ≤ q) : 0 ≤ lowerPart q := fun _ ↦ hq _

theorem lower_value (hq : 0 ≤ q) (hx : InQ3 D F x) :
    realVec (lowerPart q) ⬝ᵥ (realMat D *ᵥ x) ≤ slack D F q x := by
  let t := low κ (lowerPart q)
  have ht : t ≤ q := by
    rintro ⟨i|j,b⟩ <;> cases b
    · exact le_rfl
    all_goals exact hq _
  have hs := slack_nn (sub_nonneg.mpr ht) hx
  have he := read_add D F (q-t) t x
  have hb := beta_add (q-t) t
  rw [sub_add_cancel] at he hb
  rw [show t = low κ (lowerPart q) from rfl,low_read] at he
  rw [show t = low κ (lowerPart q) from rfl,low_beta] at hb
  unfold slack at hs ⊢
  linarith

theorem lower_hit (hm : MassRows D F γ) (hr : PositionRay D r)
    (ht : TargetResidue γ (-r)) (hq : 0 ≤ q) (hs : slack D F q (realVec (-r)) < 0) :
    0 < lowerPart q ⬝ᵥ (D *ᵥ r) := by
  by_contra! hn
  have hz : lowerPart q ⬝ᵥ (D *ᵥ r) = 0 :=
    hn.antisymm (sum_nonneg fun i _ ↦ mul_nonneg (lower_nn hq i) (hr.2 i))
  have he (i) : q (.inl i,false) * (D *ᵥ r) i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (lower_nn hq i) (hr.2 i))).mp hz i (mem_univ i)
  apply hs.not_ge
  rw [slack_sum]
  refine sum_nonneg fun a _ ↦ ?_
  have h0 : 0 ≤ realVec q a := by simpa using (show 0 ≤ q a from hq a)
  rcases a with ⟨i|j,b⟩
  · rw [slack_atom,read_old,← realVec_mulVec,mulVec_neg]
    simp only [realVec_apply,Pi.neg_apply]
    cases b
    · simp only [Bool.false_eq_true,ite_false,Int.cast_neg,mul_neg,
        ← Int.cast_mul,he]
      simp
    refine mul_nonneg h0 ?_
    rcases hr.binary hm.tu i with e|e <;> norm_num [e]
  rw [slack_atom]
  refine mul_nonneg h0 ?_
  split <;> linarith [neg_reading hm hr ht j]


end Projection
end GroupOptimization.TrimodularIP.Sites

import TrimodularIP.Positive.PriceOne
import TrimodularIP.Positive.Half

/-!
# Paying for support patches directly in position coordinates

A support patch costs the total price of its nonzero positions. The cost
of the patch needed for a tangent step is bounded by three times the
base price plus the price on old zeros. No lifting of a rounded fiber
vertex is required.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ} {B C : Finset τ} {f : τ → ι}

variable {ℓ : ι → ℝ} {P Q : Set ι}

def fee (ℓ : ι → ℝ) (P : Set ι) : ℝ := ∑ i, if i ∈ P then ℓ i else 0

def supp (D : Matrix ι (Fin n) ℤ) (x : Fin n → ℝ) := support (realMat D *ᵥ x)

structure Loss (D : Matrix ι (Fin n) ℤ) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (ℓ : ι → ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  eval : ∀ x, ℓ ⬝ᵥ (realMat D *ᵥ x) = L x

theorem fee_empty (ℓ : ι → ℝ) : fee ℓ ∅ = 0 := by simp [fee]

theorem fee_nonneg (h : 0 ≤ ℓ) (P : Set ι) : 0 ≤ fee ℓ P :=
  sum_nonneg fun i _ ↦ by split; exact h i; exact le_rfl

theorem fee_mono (h : 0 ≤ ℓ) (hp : P ⊆ Q) : fee ℓ P ≤ fee ℓ Q := by
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ P
  · simp [hi,hp hi]
  simp [hi]
  split
  · exact h i
  · exact le_rfl

theorem fee_union (h : 0 ≤ ℓ) (P Q : Set ι) :
    fee ℓ (P ∪ Q) ≤ fee ℓ P + fee ℓ Q := by
  unfold fee
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi : 0 ≤ ℓ i := h i
  by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [hp,hq,hi]


theorem fee_iUnion {α : Type} (h : 0 ≤ ℓ) (A : Finset α) (p : α → Set ι) :
    fee ℓ (⋃ i ∈ A, p i) ≤ ∑ i ∈ A, fee ℓ (p i) := by
  induction A using Finset.induction_on with
  | empty => simp [fee_empty]
  | @insert i A hi ih =>
    rw [sum_insert hi]
    simp only [Finset.set_biUnion_insert]
    exact (fee_union h _ _).trans (add_le_add_right ih _)

omit [Fintype κ] in
theorem Loss.price (h : Loss D L ℓ) (hy : On D P y) (hf : InQ3 D F y) :
    L y ≤ fee ℓ P := by
  rw [← h.eval]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ P
  · rw [ite_eq_left hi]
    simpa using mul_le_mul_of_nonneg_left (hf.1 i).2 (show 0 ≤ ℓ i from h.nonneg i)
  · simp [hi,hy.off hi]

omit [Fintype κ] in
theorem Loss.ray (h : Loss D L ℓ) (hm : MassRows D F γ) (hq : PositionRay D q) :
    fee ℓ (supp D (realVec q)) = L (realVec q) := by
  rw [← h.eval,fee,supp,← realVec_mulVec]
  apply sum_congr rfl
  intro i _
  rcases hq.binary hm.tu i with he|he <;> simp [mem_support,he]

theorem Loss.vertex (h : Loss D L ℓ) {p : ℤ} (hc : Chart D F γ v p) :
    fee ℓ (supp D v) ≤ 3 * L v := by
  rw [← h.eval,dotProduct,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hl : 0 ≤ ℓ i := h.nonneg i
  have hn := (hc.feasible.1 i).1
  split
  · next hi =>
    have hp := hn.lt_of_ne (Ne.symm (show (realMat D *ᵥ v) i ≠ 0 from hi))
    obtain ⟨a,ha⟩ := hc.grid (.inl i)
    rw [read_old] at ha
    have ha₀ : 0 < a := by exact_mod_cast (show (0:ℝ) < a by rw [← ha]; exact mul_pos hc.pos hp)
    have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have he : 1 ≤ 3 * (realMat D *ᵥ v) i := by
      rcases hc.prime with rfl|rfl <;> norm_num at ha <;> linarith
    linarith [mul_le_mul_of_nonneg_left he hl]
  · exact mul_nonneg (by norm_num) (mul_nonneg hl hn)

theorem Loss.direction (h : Loss D L ℓ) {q : ι ⊕ κ → ℤ} (hn : 0 ≤ q)
    (he : T D F v y = realVec q) :
    fee ℓ (supp D y \ supp D v) ≤ oldLoss D κ v ℓ ⬝ᵥ T D F v y := by
  rw [old_eval]
  apply sum_le_sum
  intro i _
  by_cases hi : (realMat D *ᵥ v) i = 0
  · have hd : (realMat D *ᵥ y) i = (q (.inl i) : ℝ) := (T_old hi).symm.trans (congrFun he _)
    have hq : 0 ≤ q (.inl i) := hn _
    rcases hq.eq_or_lt with hq'|hq'
    · simp [supp,mem_support,hi,hd,← hq']
    have h₁ : (1:ℝ) ≤ q (.inl i) := by exact_mod_cast (show 1 ≤ q (.inl i) by omega)
    have hb := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ℓ i from h.nonneg i)
    simpa [supp,mem_support,hi,hd,hq'.ne'] using hb
  simp [supp,mem_support,hi]

end GroupOptimization.TrimodularIP.Positive

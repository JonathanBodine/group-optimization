import TrimodularIP.Positive.NoUpper

/-!
# Triple-sum domination on the old cone
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {q : Fin n → ℤ} {b : ι ⊕ κ → ℤ}

def phi (F : Matrix κ (Fin n) ℝ) (m : κ → ℤ) (x : Fin n → ℝ) : ℝ :=
  -(realVec m ⬝ᵥ (F *ᵥ x))

structure Triple (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (j : κ) (S : Set ι) (m : κ → ℤ) : Prop where
  nonneg : 0 ≤ m
  count : ∑ i, m i = 3
  dominates : ∀ y, On D S y → 0 ≤ realMat D *ᵥ y → gain F j y ≤ phi F m y

theorem Certificate.triple (h : Certificate D F j v S b) (hm : MassRows D F γ)
    (hq : PositionRay D q) (ho : On D S (realVec q)) (hg : gain F j (realVec q) = 3) :
    ∃ m, Triple D F j S m := by
  have hu := h.no_upper hm hq ho hg
  let m := lower D F v b
  refine ⟨m,?_,?_,?_⟩
  · intro i
    change 0 ≤ if read D F v (.inr i) = 0 then b (.inr i) else 0
    split
    · exact h.nonneg _
    · exact le_rfl
  · have he := h.origin
    rw [tight_split hu] at he
    have hz (i : ι) : (if (realMat D *ᵥ v) i = 0 then
        realVec b (.inl i) * (realMat D *ᵥ (-v)) i else 0) = 0 := by
      split
      · next e => simp [mulVec_neg,e]
      · rfl
    simp only [hz,sum_const_zero,zero_add] at he
    have ht : realVec m ⬝ᵥ (F *ᵥ (-v)) = ((∑ i, m i : ℤ):ℝ) / 3 := by
      rw [dotProduct,Int.cast_sum,sum_div]
      apply sum_congr rfl
      intro i _
      rw [mulVec_neg,Pi.neg_apply,realVec_apply]
      unfold m lower
      split
      · next h' => rw [read_loose] at h'; rw [show (F *ᵥ v) i = -1/3 by linarith]; ring
      · simp
    exact_mod_cast (show ((∑ i, m i : ℤ):ℝ) = 3 by linarith)
  intro x hx hn
  have he := h.eval x hx
  rw [tight_split hu] at he
  have hp : 0 ≤ ∑ i, if (realMat D *ᵥ v) i = 0 then
        realVec b (.inl i) * (realMat D *ᵥ x) i else 0 := by
    refine sum_nonneg fun i _ ↦ ?_
    split
    · have hn' : (0:ℝ) ≤ b (.inl i) := by
        exact_mod_cast (show 0 ≤ b (.inl i) from h.nonneg _)
      exact mul_nonneg hn' (hn i)
    · exact le_rfl
  unfold phi m
  linarith

end GroupOptimization.TrimodularIP.Positive

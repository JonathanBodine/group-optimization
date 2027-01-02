import TrimodularIP.Positive.Independent
import TrimodularIP.Positive.TailProbability

/-! # Choosing all ordered triples at once (§10, Step 4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Finset Function Independent
open scoped Classical

variable {ι τ : Type} [Fintype τ] {w : τ → ℝ} {B : Finset τ} {f : τ → ι}
  {I : Finset ι} {a b : ℝ} {P : ι → ι → Prop} {Q : ι → ι → ι → Prop}

/-- Repeated sites count as a failure, even if Q holds. -/
def orderedTriple (I : Finset ι) (Q : ι → ι → ι → Prop) (x : Fin 3 → I) :=
  x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧ Q (x 0).val (x 1).val (x 2).val

theorem Tails.triple_draw (h : Tails w B f I P Q a b)
    (hw : 0 < mass w B f I) (hb : 0 ≤ b) :
    failure (siteProb w B f I) (orderedTriple I Q) ≤ (3+a+b) / mass w B f I := by
  refine le_trans ?_ (h.triple_probability hw hb)
  unfold Independent.failure
  let e : (I × (I × I)) ≃ (Fin 3 → I) :=
    (Equiv.prodCongr (Equiv.refl I) (finTwoArrowEquiv I).symm).trans
      (Fin.consEquiv (fun _ : Fin 3 ↦ I))
  refine le_trans (b := ∑ t : I × (I × I), if orderedTriple I Q (e t) then 0 else
    joint (siteProb w B f I) (e t)) ?_ ?_
  · apply le_of_eq
    symm
    have he : (fun a b : Fin 3 ↦ Classical.propDecidable (a = b)) = instDecidableEqFin 3 :=
      Subsingleton.elim _ _
    rw [he]
    apply Fintype.sum_equiv e
    exact fun _ ↦ rfl
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro p _
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro k _
  simp only [joint,Fin.prod_univ_three,orderedTriple]
  exact le_rfl

theorem Tails.ordered_probability (h : Tails w B f I P Q a b)
    (hw : 0 < mass w B f I) (hb : 0 ≤ b) (m : ℕ) :
    failure (siteProb w B f I) (fun x : Fin m → I ↦
      ∀ u : Fin 3 → Fin m, Injective u → orderedTriple I Q (x ∘ u)) ≤
        (m : ℝ)^3 * ((3+a+b) / mass w B f I) := by
  refine le_trans (union_bound (h.prob_nonneg hw) (h.prob_sum hw) (Fin m) _) ?_
  simp only [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (h.triple_draw hw hb) (by positivity)

/-- If the union bound is strictly below one, there is a set of m
distinct sites satisfying Q in *every* ordering of each triple. -/
theorem Tails.ordered_sample (h : Tails w B f I P Q a b)
    (hw : 0 < mass w B f I) (hb : 0 ≤ b) (m : ℕ) (hm : 3 ≤ m)
    (hs : (m : ℝ)^3 * (3+a+b) < mass w B f I) :
    ∃ U ⊆ I, U.card = m ∧ ∀ p ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      p ≠ j → p ≠ k → j ≠ k → Q p j k := by
  have hp := h.ordered_probability hw hb m
  rw [← mul_div_assoc] at hp
  obtain ⟨x,hx⟩ := exists_of_failure_lt_one (h.prob_sum hw) (hp.trans_lt ((div_lt_one hw).mpr hs))
  have good (p j k : Fin m) (hpj : p ≠ j) (hpk : p ≠ k) (hjk : j ≠ k) :
      x p ≠ x j ∧ x p ≠ x k ∧ x j ≠ x k ∧ Q (x p).val (x j).val (x k).val := by
    apply hx ![p,j,k]
    intro i l
    fin_cases i <;> fin_cases l <;> simp [hpj,hpk,hjk,hpj.symm,hpk.symm,hjk.symm]
  let y := fun i ↦ (x i).val
  have hi : Injective y := by
    intro p j he
    by_contra hn
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,j} : Finset (Fin m)).card < (univ : Finset (Fin m)).card by simp [hn]; omega)
    simp only [mem_insert,mem_singleton,not_or] at hk
    exact (good p j k hn (Ne.symm hk.1) (Ne.symm hk.2)).1 (Subtype.ext he)
  refine ⟨univ.image y,?_,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact (x j).property
  intro a ha b hb c hc hab hac hbc
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  exact (good p j k (fun e ↦ hab (congrArg y e)) (fun e ↦ hac (congrArg y e))
    (fun e ↦ hbc (congrArg y e))).2.2.2

end GroupOptimization.TrimodularIP.Positive

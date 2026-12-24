import TrimodularIP.Algorithm.PackingPrices

/-!
# The cover interpretation preceding Theorem 1.3

For one point of the cone, the minimum fractional cover cost equals the
largest total charged weight among decompositions of that point. The
budget need not be a global bound. Neither the loose inequalities nor
the loss bound enter this equivalence.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Negative Finset Sites
open scoped Classical

variable {ι τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {γ : Fin n → ℤ} {z : Fin n → ℝ}

/-- A cover pays for the charged part of every representation of z,
including repeated rays and zero-weight terms. -/
theorem chargedWeight_le_cover {c : ι → ℝ} (hc : 0 ≤ c)
    (hpay : ∀ s, PositionRay D s → Charged γ s → 1 ≤ c ⬝ᵥ realVec (D *ᵥ s))
    [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ) (hw : 0 ≤ w)
    (hr : ∀ i, 0 < w i → PositionRay D (r i)) (he : (∑ i, w i • realVec (r i)) = z) :
    (∑ i, if Charged γ (r i) then w i else 0) ≤ c ⬝ᵥ (realMat D *ᵥ z) := by
  rw [← he, mulVec_sum, dotProduct_sum]
  apply sum_le_sum
  intro i _
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  rcases (show 0 ≤ w i from hw i).eq_or_lt with hi | hi
  · simp [← hi]
  split
  · rename_i hp
    rw [← realVec_mulVec]
    exact le_mul_of_one_le_right hi.le (hpay _ (hr i hi) hp)
  · exact mul_nonneg hi.le (sum_nonneg fun j _ ↦ mul_nonneg (hc j) ((hr i hi).nonneg j))

/-- The finite LP on nonnegative circuits can leave slack in the packing.
Complete it to an exact decomposition and use weak duality to recover
equality of the charged weight and the cover cost. -/
theorem tightChargedCover (hi : HasIdentityRows D) (htu : D.IsTotallyUnimodular)
    (γ : Fin n → ℤ) (hz : 0 ≤ realMat D *ᵥ z) :
    ∃ c : ι → ℝ, 0 ≤ c ∧
      (∀ s, PositionRay D s → Charged γ s → 1 ≤ c ⬝ᵥ realVec (D *ᵥ s)) ∧
      ∃ (τ : Type) (_inst : Fintype τ) (r : τ → Fin n → ℤ) (w : τ → ℝ),
        0 ≤ w ∧ (∀ i, PositionRay D (r i)) ∧ (∑ i, w i • realVec (r i)) = z ∧
          (∑ i, if Charged γ (r i) then w i else 0) = c ⬝ᵥ (realMat D *ᵥ z) := by
  let _ : Finite (Dir (columns D)) := Dir.finite (UnitSpace.of_columns htu)
  let _ := Fintype.ofFinite (Dir (columns D))
  have h := hi.empty htu
  choose r hr using fun q : Dir (columns D) ↦ h.lift q.mem
  obtain ⟨w,c,hw,hc,hcov,cost⟩ := Negative.dual hz
    (fun q : Dir (columns D) ↦ if Charged γ (r q) then 1 else 0)
    (by intro q; split <;> norm_num)
  have pay : ∀ s, PositionRay D s → Charged γ s → 1 ≤ c ⬝ᵥ realVec (D *ᵥ s) := by
    intro s hs hch
    let q : Dir (columns D) := ⟨D *ᵥ s, hs⟩
    have eq : r q = s := hi.int_injective (hr q)
    have hq : Charged γ (r q) := eq.symm ▸ hch
    have bound := hcov q
    simp only [hq, ↓reduceIte] at bound
    exact bound
  have hn : 0 ≤ realMat D *ᵥ (z - displacement r w) := by
    rw [mulVec_sub, positions_displacement]
    apply sub_nonneg.mpr
    simpa only [← realVec_mulVec, hr] using
      (show (∑ q, w q • realVec q.vec) ≤ realMat D *ᵥ z from hw.le)
  obtain ⟨k,s,v,_,hv,he⟩ := decomposePositionReal h hn
  let a := Sum.elim r s
  let b := Sum.elim w v
  have hp : 0 ≤ b := by
    rintro (q|j)
    · exact hw.nn q
    · exact (hv j).2.le
  have ha : ∀ i, PositionRay D (a i) := by
    rintro (q|j)
    · change PositionRay D (r q)
      unfold PositionRay
      rw [hr]
      exact ⟨q.circ,q.nn⟩
    · exact (hv j).1
  have hb : (∑ i, b i • realVec (a i)) = z := by
    rw [Fintype.sum_sum_type]
    change displacement r w + (∑ i, v i • realVec (s i)) = z
    rw [he, add_sub_cancel]
  refine ⟨c,hc,pay,_,inferInstance,a,b,hp,ha,hb,
    le_antisymm (chargedWeight_le_cover hc pay a b hp (fun i _ ↦ ha i) hb) ?_⟩
  rw [cost, Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg
  · simp only [a,b,Sum.elim_inl,mul_ite,mul_one,mul_zero]
    exact le_rfl
  · apply sum_nonneg
    intro j _
    split
    · exact (hv j).2.le
    · exact le_rfl

/-- The equivalence immediately before Theorem 1.3 for any real budget. -/
theorem cover_iff_chargedWeight (hi : HasIdentityRows D) (htu : D.IsTotallyUnimodular)
    (γ : Fin n → ℤ) (hz : 0 ≤ realMat D *ᵥ z) (R : ℝ) :
    (∃ c : ι → ℝ, 0 ≤ c ∧ c ⬝ᵥ (realMat D *ᵥ z) ≤ R ∧
      ∀ s, PositionRay D s → Charged γ s → 1 ≤ c ⬝ᵥ realVec (D *ᵥ s)) ↔
    ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ), 0 ≤ w →
      (∀ i, 0 < w i → PositionRay D (r i)) → (∑ i, w i • realVec (r i)) = z →
      (∑ i, if Charged γ (r i) then w i else 0) ≤ R := by
  constructor
  · rintro ⟨c,hc,hbudget,hpay⟩ τ _ r w hw hr he
    exact (chargedWeight_le_cover hc hpay r w hw hr he).trans hbudget
  · intro h
    obtain ⟨c,hc,hpay,τ,inst,r,w,hw,hr,he,cost⟩ := tightChargedCover hi htu γ hz
    exact ⟨c, hc, cost ▸ h r w hw (fun i _ ↦ hr i) he, hpay⟩

end GroupOptimization.TrimodularIP

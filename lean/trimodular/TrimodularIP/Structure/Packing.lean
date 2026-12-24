import TrimodularIP.Structure.RayBounds
import TrimodularIP.Rounding.RealPacking

/-!
# Packings and the loss budget

These are the packing reductions in the opening of Lemma 9.2 and the
last step of Theorem 1.3. Every sum is over the input index type, so that
zero coefficients and multiple copies of a ray require no special treatment.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ q : Fin n → ℤ}
  {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {z x : Fin n → ℝ}
  {r : τ → Fin n → ℤ} {w v : τ → ℝ}



variable [Fintype ι]

/-- The two remaining possible gains after discarding residue two. -/
theorem MassRows.other_gains (h : MassRows D F γ) (hr : PositionRay D q)
    (hc : Charged γ q) (ht : ¬TargetResidue γ q) (j : κ) :
    gain F j (realVec q) = 1 ∨ gain F j (realVec q) = -2 := by
  obtain ⟨t,he⟩ := h.gain_eq q j
  have hb := abs_le.mp (h.loose_le hr j)
  rw [he]
  unfold gain at he
  have lo : (-3 : ℤ) ≤ γ ⬝ᵥ q + 3 * t := by
    exact_mod_cast (show (-3 : ℝ) ≤ ((γ ⬝ᵥ q + 3 * t : ℤ) : ℝ) by linarith)
  have hi : γ ⬝ᵥ q + 3 * t ≤ (3 : ℤ) := by
    exact_mod_cast (show ((γ ⬝ᵥ q + 3 * t : ℤ) : ℝ) ≤ 3 by linarith)
  unfold TargetResidue at ht
  unfold Charged at hc
  have hh : γ ⬝ᵥ q + 3 * t = 1 ∨ γ ⬝ᵥ q + 3 * t = -2 := by omega
  exact_mod_cast hh

variable [Fintype τ]

omit [Fintype ι] in
theorem price_displacement (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (r : τ → Fin n → ℤ)
    (w : τ → ℝ) : L (displacement r w) = ∑ i, w i * L (realVec (r i)) := by
  simp only [displacement, map_sum, map_smul, smul_eq_mul]

omit [Fintype ι] in
theorem positions_displacement (D : Matrix ι (Fin n) ℤ) (r : τ → Fin n → ℤ)
    (w : τ → ℝ) : realMat D *ᵥ displacement r w =
      ∑ i, w i • (realMat D *ᵥ realVec (r i)) := by
  simp only [displacement, mulVec_sum, mulVec_smul]

theorem Packing.le (h : Packing D z r w) (hv : 0 ≤ v) (hvw : v ≤ w) :
    realMat D *ᵥ displacement r v ≤ realMat D *ᵥ displacement r w := by
  rw [positions_displacement, positions_displacement]
  apply sum_le_sum
  intro i _
  rcases lt_or_eq_of_le (show 0 ≤ w i from h.nonneg i) with hi|hi
  · exact smul_le_smul_of_nonneg_right (hvw i) (h.rays i hi).nonneg
  · have hv0 := le_antisymm ((hvw i).trans hi.ge) (hv i)
    rw [← hi,hv0]

theorem Packing.mono (h : Packing D z r w) (hv : 0 ≤ v) (hvw : v ≤ w) :
    Packing D z r v :=
  ⟨hv,fun i hi ↦ h.rays i (hi.trans_le (hvw i)), (h.le hv hvw).trans h.below⟩

theorem Packing.restrict (h : Packing D z r w) (p : τ → Prop) [DecidablePred p] :
    Packing D z r (fun i ↦ if p i then w i else 0) := by
  apply h.mono <;> intro i <;> simp only [Pi.zero_apply] <;> split <;>
    first | exact h.nonneg i | exact le_rfl

theorem Packing.in_cone (h : Packing D z r w) : 0 ≤ realMat D *ᵥ displacement r w := by
  simpa [displacement] using h.le (v := 0) le_rfl h.nonneg

theorem Packing.face (h : Packing D z r w) : OnSupportFace D z (displacement r w) :=
  OnSupportFace.of_le h.in_cone h.below

theorem Packing.loss_bound (h : Packing D z r w) (hM : MassData D F γ L z) :
    (∑ i, w i * L (realVec (r i))) ≤ 2 := by
  rw [← price_displacement]
  exact (hM.price.mono h.below).trans hM.loss

/-- Price Markov bound, also used in the cheap-ray truncation of §10. -/
theorem Packing.heavy_bound (h : Packing D z r w) (hM : MassData D F γ L z)
    (p : τ → Prop) [DecidablePred p] (t : ℝ)
    (hpay : ∀ i, 0 < w i → p i → t ≤ L (realVec (r i))) :
    (∑ i, if p i then w i else 0) * t ≤ 2 := by
  rw [sum_mul]
  refine le_trans ?_ ((h.restrict p).loss_bound hM)
  apply sum_le_sum
  intro i _
  by_cases hp : p i
  · simp only [hp, ↓reduceIte]
    rcases lt_or_eq_of_le (show 0 ≤ w i from h.nonneg i) with hi|hi
    · exact mul_le_mul_of_nonneg_left (hpay i hi hp) hi.le
    · simp [← hi]
  simp [hp]

theorem Packing.target_weight (h : Packing D z r w) (hM : MassData D F γ L z) :
    (∑ i, if TargetResidue γ (r i) then w i else 0) ≤ 2 := by
  simpa using h.heavy_bound hM (fun i ↦ TargetResidue γ (r i)) 1
    (fun i hi ht ↦ (hM.excluded _ (hM.rows.target_in_box (h.rays i hi) ht) ht).le)

/-- The final deduction of Theorem 1.3. A representation is a packing,
and its restriction to charged indices is again a packing. -/
theorem weightOfChargedCircuits_of_packing (h : ChargedPackingBound) :
    WeightOfChargedCircuits := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max 2 ⌈B⌉₊,le_max_left _ _,?_⟩
  intro ι κ _ _ n D F γ L z hM τ _ r w hw hr he
  have hp : Packing D z r w := ⟨hw, hr, he ▸ le_rfl⟩
  refine le_trans (hB D F γ L z hM r _ (hp.restrict (fun i ↦ Charged γ (r i))) ?_) ?_
  · intro i hi
    by_contra hn
    simp [hn] at hi
  · exact (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem weightOfChargedCircuits_of_onesign (h : ReductionToNonnegativeGains)
    (hpos : PositiveGains) : WeightOfChargedCircuits :=
  weightOfChargedCircuits_of_packing (h hpos)

end GroupOptimization.TrimodularIP

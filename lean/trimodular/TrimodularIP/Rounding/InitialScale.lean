import TrimodularIP.Rounding.Doubling
import TrimodularChallenges.Gains

/-!
# Initial weighted list for dyadic batching (lem:dyadic)

Scale a packing of weight at least T uniformly down to T. Round the
coefficients down to multiples of d, using one copy per multiple. Expensive
entries can then be transferred to the reserve at once, as their contribution
to ε times the weight minus the loss is negative.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching

open Circuits Matrix Finset
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} [Fintype τ]

/-- An entry with an integral multiplicity contributes that many copies. -/
def copies (r : τ → Fin n → ℤ) (m : τ → ℕ) : Rays n :=
  ∑ i, Multiset.replicate (m i) (r i)

theorem card_copies (r : τ → Fin n → ℤ) (m : τ → ℕ) :
    ((copies r m).card : ℝ) = ∑ i, (m i : ℝ) := by
  simp [copies, Multiset.card_sum]

theorem total_copies (r : τ → Fin n → ℤ) (m : τ → ℕ) (d : ℝ) :
    d • totalVec (copies r m) = displacement r (fun i ↦ d * m i) := by
  let h : Rays n →+ (Fin n → ℝ) := ⟨⟨totalVec, totalVec_empty⟩, totalVec_add⟩
  change d • h (∑ i, Multiset.replicate (m i) (r i)) = _
  rw [map_sum, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  change d • realVec (Multiset.replicate (m i) (r i)).sum = _
  rw [Multiset.sum_replicate, mul_smul]
  ext j
  simp

theorem mem_copies {r : τ → Fin n → ℤ} {m : τ → ℕ} {x : Fin n → ℤ}
    (hx : x ∈ copies r m) : ∃ i, 0 < m i ∧ x = r i := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
  obtain ⟨h, e⟩ := Multiset.mem_replicate.mp hi
  exact ⟨i, Nat.pos_of_ne_zero h, e⟩

/-- Round a coefficient list down after normalization. This bound is
independent of the dimension or number of entries. -/
theorem multiplicities {w : τ → ℝ} (hw : 0 ≤ w) {T d : ℝ}
    (hT : 0 < T) (hle : T ≤ ∑ i, w i) (hd : 0 < d) (hsmall : d * Fintype.card τ ≤ 1) :
    ∃ m : τ → ℕ, (∀ i, d * m i ≤ w i) ∧
      T - 1 ≤ d * ∑ i, (m i : ℝ) ∧ d * ∑ i, (m i : ℝ) ≤ T := by
  let W := ∑ i, w i
  have hW : 0 < W := hT.trans_le hle
  let u : τ → ℝ := fun i ↦ T / W * w i
  have hu (i) : 0 ≤ u i := mul_nonneg (div_nonneg hT.le hW.le) (hw i)
  have hu' (i) : u i ≤ w i :=
    mul_le_of_le_one_left (hw i) ((div_le_one hW).mpr hle)
  have hus : ∑ i, u i = T := by
    unfold u
    rw [← mul_sum]
    exact div_mul_cancel₀ _ hW.ne'
  let m : τ → ℕ := fun i ↦ ⌊u i / d⌋₊
  have hm (i) : d * m i ≤ u i := by
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hu i) hd.le))
  have hm' (i) : u i ≤ d * m i + d := by
    have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u i / d))
    change u i < ((m i : ℝ) + 1) * d at h
    linarith
  refine ⟨m, fun i ↦ (hm i).trans (hu' i), ?_, ?_⟩
  · have h := sum_le_sum (s := univ) fun i _ ↦ hm' i
    rw [hus, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  · rw [mul_sum, ← hus]
    exact sum_le_sum fun i _ ↦ hm i

variable [Fintype ι]

theorem placement_mono {D : Matrix ι (Fin n) ℤ} {r : τ → Fin n → ℤ}
    {w w' : τ → ℝ} (hw : 0 ≤ w') (hle : w' ≤ w)
    (hr : ∀ i, 0 < w i → PositionRay D (r i)) :
    realMat D *ᵥ displacement r w' ≤ realMat D *ᵥ displacement r w := by
  unfold displacement
  rw [mulVec_sum, mulVec_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mulVec_smul, mulVec_smul]
  rcases (hle i).eq_or_lt with hi | hi
  · exact (congrArg (fun t : ℝ ↦ t • (realMat D *ᵥ realVec (r i))) hi).le
  · exact smul_le_smul_of_nonneg_right hi.le (hr i (lt_of_le_of_lt (hw i) hi)).nonneg

namespace System

variable {X : System ι κ n} {T d : ℝ} {z : Fin n → ℝ} {s : Rays n}

private theorem height_sum {H : (Fin n → ℝ) →ₗ[ℝ] ℝ} {q : ℝ}
    (h : ∀ r ∈ s, H (realVec r) = q) :
    H (totalVec s) = q * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [totalVec_cons, map_add, h _ (Multiset.mem_cons_self _ _),
      ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)), Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The price credit absorbs loss and expensive entries removed at the
initial scale. -/
theorem initial_list (hR : ∀ i, |(stacked X.D X.F *ᵥ z) i| ≤ 1) (hL : X.L z ≤ 2)
    (hd : 0 < d) (hs : ∀ r ∈ s, PositionRay X.D r ∧ Fixed X.D X.I (realVec r) ∧
      X.H (realVec r) = X.q) (hbelow : realMat X.D *ᵥ (d • totalVec s) ≤ realMat X.D *ᵥ z)
    (hlo : T - 1 ≤ d * s.card) (hup : d * s.card ≤ T) : X.Stage T d (X.keep s) z 0 := by
  have hsub : X.keep s ≤ s := Multiset.filter_le _ _
  refine ⟨?_, ?_, hL, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr, hh⟩ := Multiset.mem_filter.mp hr
    exact ⟨(hs r hr).1, (hs r hr).2.1, hh⟩
  · apply le_trans _ hbelow
    rw [mulVec_smul, mulVec_smul]
    exact smul_le_smul_of_nonneg_left
      (positionRaySum_le (fun r hr ↦ (hs r hr).1) hsub) hd.le
  · intro i
    linarith [hR i]
  · have hcard : ((X.keep s).card : ℝ) ≤ s.card := by
      exact_mod_cast Multiset.card_le_card hsub
    linarith [mul_le_mul_of_nonneg_left hcard hd.le]
  · have h := (X.keep_bounds (s := s)
      (fun r hr ↦ ⟨(hs r hr).1, Or.inr (hs r hr).2.2⟩)).2
    rw [height_sum (fun r hr ↦ (hs r hr).2.2)] at h
    have hbound : X.ε * s.card ≤ X.L (totalVec s) + X.credit (X.keep s) := by
      apply le_of_mul_le_mul_left _ (show 0 < X.q by linarith [X.height])
      linarith
    have hprice := X.price.mono hbelow
    rw [map_smul, smul_eq_mul] at hprice
    linarith [mul_le_mul_of_nonneg_left hbound hd.le,
      mul_le_mul_of_nonneg_left hlo X.threshold_pos.le]

/-- Choose a sufficiently fine initial scale and realize the scaled
packing with integer multiplicities. -/
theorem initial_stage (hR : ∀ i, |(stacked X.D X.F *ᵥ z) i| ≤ 1) (hL : X.L z ≤ 2)
    {r : τ → Fin n → ℤ} {w : τ → ℝ} (hp : Packing X.D z r w)
    (hr : ∀ i, 0 < w i → Fixed X.D X.I (realVec (r i)) ∧ X.H (realVec (r i)) = X.q)
    (hT : 1 ≤ T) (hweight : T ≤ ∑ i, w i) :
    ∃ (k : ℕ) (s : Rays n), scale T k < 1/T ∧ X.Stage T (scale T k) s z 0 := by
  have ht : 0 < T := by linarith
  obtain ⟨k, hk⟩ := small_scale hT (Fintype.card τ)
  have hd := scale_pos ht (k+1)
  have hs : scale T (k+1) < scale T k := by linarith [scale_double T k]
  have hsmall := (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg _)).trans hk
  have hfine : scale T (k+1) < 1/T := by
    apply hs.trans_le
    rw [le_div_iff₀ ht,mul_comm]
    exact scale_upper ht k
  obtain ⟨m, hm, hlo, hup⟩ := multiplicities hp.nonneg ht hweight hd hsmall
  refine ⟨k+1, X.keep (copies r m), hfine, initial_list hR hL hd ?_ ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_copies hx
    have hwi : 0 < w i := lt_of_lt_of_le (by positivity) (hm i)
    exact ⟨hp.rays i hwi, hr i hwi⟩
  · rw [total_copies]
    exact (placement_mono (fun i ↦ mul_nonneg hd.le (Nat.cast_nonneg _)) hm hp.rays).trans hp.below
  · rwa [card_copies]
  · rwa [card_copies]

end System
end GroupOptimization.TrimodularIP.Batching

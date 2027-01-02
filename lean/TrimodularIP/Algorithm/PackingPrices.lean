import TrimodularChallenges.Prices
import TrimodularIP.Negative.Dual
import TrimodularIP.Structure.Extreme

/-!
# From charged weight to feasible prices (last paragraph of Lemma 3.4)

Extend the packing by a real ray decomposition of its slack. Use the
same finite dual LP as in Section 9 and truncate the dual row.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Negative Finset Sites
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {n R T : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {z : Fin n → ℝ}

theorem weightBoundAt_iff :
    WeightOfChargedCircuits ↔ ∃ R, 2 ≤ R ∧ WeightBoundAt R := Iff.rfl

theorem WeightBoundAt.packing (hb : WeightBoundAt R) (h : MassData D F γ L z)
    {r : τ → Fin n → ℤ} {w : τ → ℝ} (hp : Packing D z r w)
    (hc : ∀ i, 0 < w i → Charged γ (r i)) : (∑ i, w i) ≤ (R : ℝ) := by
  have hn : 0 ≤ realMat D *ᵥ (z - displacement r w) := by
    rw [mulVec_sub]
    exact sub_nonneg.mpr hp.below
  obtain ⟨k,s,v,_,hv,he⟩ := decomposePositionReal h.rows.rounding hn
  have hh := hb D F γ L z h (Sum.elim r s) (Sum.elim w v)
    (by rintro (i|j); exact hp.nonneg i; exact (hv j).2.le)
    (by rintro (i|j); exact hp.rays i; exact fun _ ↦ (hv j).1)
    (by
      rw [Fintype.sum_sum_type]
      change displacement r w + (∑ i, v i • realVec (s i)) = z
      rw [he,add_sub_cancel])
  rw [Fintype.sum_sum_type] at hh
  apply le_trans _ hh
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro i _
    change w i ≤ if Charged γ (r i) then w i else 0
    split
    · exact le_rfl
    · rename_i hne
      exact le_of_not_gt (fun hw ↦ hne (hc i hw))
  · apply sum_nonneg
    intro j _
    split
    · exact (hv j).2.le
    · exact le_rfl

theorem cover_min_one {c : ι → ℝ} {q : ι → ℤ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hp : 1 ≤ c ⬝ᵥ realVec q) :
    1 ≤ (fun i ↦ min (c i) 1) ⬝ᵥ realVec q := by
  by_cases h : ∀ i, q i ≠ 0 → c i ≤ 1
  · refine hp.trans (sum_le_sum fun i _ ↦ ?_)
    dsimp only
    by_cases ht : q i = 0
    · simp [ht]
    · rw [min_eq_left (h i ht)]
  push Not at h
  obtain ⟨i,hne,hgt⟩ := h
  have hm : 1 ≤ q i := by have : 0 ≤ q i := hq i; omega
  refine le_trans ?_ (single_le_sum (s := univ)
    (f := fun i ↦ min (c i) 1 * realVec q i)
    (fun j _ ↦ mul_nonneg (le_min (hc j) zero_le_one) ?_) (mem_univ i))
  · rw [min_eq_right hgt.le,one_mul,realVec_apply]
    exact_mod_cast hm
  · rw [realVec_apply]
    exact_mod_cast hq j

theorem WeightBoundAt.prices (hb : WeightBoundAt R) (h : MassData D F γ L z)
    (ht : R ≤ T) : ∃ c, Prices D γ z T c := by
  let _ : Finite (Dir (columns D)) := Dir.finite (UnitSpace.of_columns h.rows.tu)
  let _ := Fintype.ofFinite (Dir (columns D))
  choose r hr using fun q : Dir (columns D) ↦ h.rows.rounding.lift q.mem
  have hx : 0 ≤ realMat D *ᵥ z := fun i ↦ (h.feasible.1 i).1
  have hcap : Cap (realMat D *ᵥ z) (fun q ↦ Charged γ (r q)) R := by
    intro w hw hc
    refine hb.packing h (r := r) ⟨hw.nn, ?_, ?_⟩ hc
    · intro q _
      unfold PositionRay
      rw [hr]
      exact ⟨q.circ,q.nn⟩
    · rw [positions_displacement]
      simpa only [← realVec_mulVec, hr] using
        (show (∑ q, w q • realVec q.vec) ≤ realMat D *ᵥ z from hw.le)
  obtain ⟨c,hc,hbudget,hcov⟩ := hcap.price hx
  refine ⟨fun i ↦ min (c i) 1,fun i ↦ le_min (hc i) zero_le_one,
    fun i ↦ min_le_right _ _,?_,?_⟩
  · refine le_trans ?_ (hbudget.trans (Nat.cast_le.mpr ht))
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hx i)
  · intro s hs hch
    let q : Dir (columns D) := ⟨D *ᵥ s, hs⟩
    have eq : r q = s := HasIdentityRows.int_injective h.rows.identityRows (hr q)
    exact cover_min_one hc hs.2 (hcov q (by rw [eq]; exact hch))

omit [Fintype κ] in
/-- Unit prices cover every position ray, even without the mass theorem.
The budget suffices once the trial reaches the number of positions. -/
theorem prices_of_large_trial (hf : InQ3 D F z) (ht : Nat.card ι ≤ T) :
    Prices D γ z T (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, ?_, ?_⟩
  · have hsum : (∑ i, (realMat D *ᵥ z) i) ≤ ∑ _i : ι, (1 : ℝ) :=
      sum_le_sum fun i _ ↦ (hf.1 i).2
    rw [Nat.card_eq_fintype_card] at ht
    simpa [dotProduct] using hsum.trans (by simpa using (Nat.cast_le (α := ℝ)).mpr ht :
      (∑ _i : ι, (1 : ℝ)) ≤ (T : ℝ))
  intro r hr _
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr.1.elementary.ne
  have hpos : 0 < realVec (D *ᵥ r) i :=
    lt_of_le_of_ne (by rw [realVec_apply]; exact_mod_cast hr.2 i) (Ne.symm hi)
  have hint : (1 : ℤ) ≤ (D *ᵥ r) i := by
    rw [realVec_apply] at hpos
    have : (0 : ℤ) < (D *ᵥ r) i := by exact_mod_cast hpos
    omega
  simp only [dotProduct, one_mul]
  refine le_trans ?_ (single_le_sum (f := realVec (D *ᵥ r)) (fun j _ ↦ ?_) (mem_univ i))
  · rw [realVec_apply]
    exact_mod_cast hint
  · rw [realVec_apply]
    exact_mod_cast hr.2 j

/-- A sufficient trial reaches either the absolute weight bound or the
number of positions. In the latter case the third outcome is impossible. -/
theorem WeightBoundAt.exists_target (hb : WeightBoundAt R) (h : MassRows D F γ)
    (hf : InQ3 D F z) (hl : ConePrice D L) (hz : L z ≤ 2) (ht : R ≤ T ∨ Nat.card ι ≤ T)
    (he : ¬∃ c, Prices D γ z T c) :
    ∃ y : Fin n → ℤ, InQ3 D F (realVec y) ∧ TargetResidue γ y ∧ L (realVec y) ≤ 1 := by
  by_contra! hn
  rcases ht with ht | ht
  · exact he (hb.prices ⟨h,hl,hf,hz,hn⟩ ht)
  · exact he ⟨_,prices_of_large_trial hf ht⟩

end GroupOptimization.TrimodularIP

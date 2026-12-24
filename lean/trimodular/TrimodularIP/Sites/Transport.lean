import TrimodularIP.Sites.Minimum
import TrimodularIP.Sites.Support
import TrimodularIP.Representatives.Integral

/-!
# Lemma 5.3 in displacement coordinates

Congruence is evaluated on the entire integer lattice. The identity
rows split the integral position map, so minimizing on displacement
coordinates gives the minimum required in the position space.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

/-- The admissible integral forms in Lemma 5.3. -/
def AdmissibleHeight (D : Matrix ι (Fin n) ℤ) (γ H : Fin n → ℤ) : Prop :=
  (∀ x, 0 ≤ realMat D *ᵥ x → 0 ≤ realVec H ⬝ᵥ x) ∧
  ∀ z : Fin n → ℤ, (3 : ℤ) ∣ H ⬝ᵥ z - γ ⬝ᵥ z

theorem minimum_exists (h : RoundingRows D F γ) {Y : Fin n → ℤ}
    (hY : 0 ≤ realMat D *ᵥ realVec Y) :
    ∃ H, AdmissibleHeight D γ H ∧
      ∀ a, AdmissibleHeight D γ a → H ⬝ᵥ Y ≤ a ⬝ᵥ Y := by
  let H (j : Fin n) := γ j % 3
  have hh : AdmissibleHeight D γ H := by
    constructor
    · intro x hx
      refine sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
      · rw [realVec_apply]
        exact_mod_cast (Int.emod_nonneg (γ j) (by decide : (3 : ℤ) ≠ 0))
      · obtain ⟨i, hi⟩ := h.identityRows j
        rw [← hi x]
        exact hx i
    · intro z
      rw [← sub_dotProduct]
      refine dvd_sum fun j _ ↦ dvd_mul_of_dvd_left ?_ _
      simp only [Pi.sub_apply, H]
      omega
  let P (t : ℤ) := ∃ a, AdmissibleHeight D γ a ∧ a ⬝ᵥ Y = t
  have hb : ∀ t, P t → 0 ≤ t := by
    rintro _ ⟨a, ha, rfl⟩
    have hn := ha.1 _ hY
    rw [realVec_dot] at hn
    exact_mod_cast hn
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := Int.exists_least_of_bdd (P := P) ⟨0, hb⟩
    ⟨_, H, hh, rfl⟩
  exact ⟨a, ha, fun b hb ↦ hm _ ⟨b, hb, rfl⟩⟩

variable [Fintype ι]

/-- An integral displacement form is the pullback of an integral
position form because D contains the identity rows. -/
theorem position_form (h : RoundingRows D F γ) (H : Fin n → ℤ) :
    ∃ a : ι → ℤ, a ᵥ* D = H := by
  choose I hi using h.identityRows
  let E : Matrix (Fin n) ι ℤ := (1 : Matrix ι ι ℤ).submatrix I id
  have he : E * D = 1 := by
    ext j k
    have hij := hi j (Pi.single k 1)
    rw [mulVec_single_one, col_apply, Pi.single_apply] at hij
    have hj : D (I j) k = if j = k then 1 else 0 := by
      by_cases e : j = k <;> simp [realMat, e] at hij ⊢ <;> exact hij
    simpa [E, Matrix.mul_apply, Matrix.one_apply] using hj
  exact ⟨H ᵥ* E, by rw [vecMul_vecMul, he, vecMul_one]⟩

theorem pullback_eval (a : ι → ℤ) (x : Fin n → ℝ) :
    realVec (a ᵥ* D) ⬝ᵥ x = realVec a ⬝ᵥ (realMat D *ᵥ x) := by
  rw [dotProduct_mulVec]
  congr 1
  ext j
  simp [vecMul, dotProduct, realMat]

/-- The full display and its lift witnesses in the original coordinates. -/
theorem display_of_minimum (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {Y H : Fin n → ℤ} {B : ℤ} (hY : ∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ B)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hH : AdmissibleHeight D γ H)
    (hmin : ∀ a, AdmissibleHeight D γ a → H ⬝ᵥ Y ≤ a ⬝ᵥ Y) :
    ∃ I : Finset ι, H = ∑ i ∈ I, D.row i ∧
      ∀ i ∈ I, ∃ r, PositionRay D r ∧ (D *ᵥ r) i = 1 ∧
        ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0 := by
  obtain ⟨a, ha⟩ := position_form h H
  have hn : ∀ x ∈ columns D, 0 ≤ x → 0 ≤ realVec a ⬝ᵥ x := by
    rintro _ ⟨x, rfl⟩ hx
    rw [mulVecLin_apply, ← pullback_eval, ha]
    exact hH.1 x hx
  have hm : ∀ b : ι → ℤ, (∀ x ∈ columns D, 0 ≤ x → 0 ≤ realVec b ⬝ᵥ x) →
      (∀ z : ι → ℤ, realVec z ∈ columns D → (3 : ℤ) ∣ b ⬝ᵥ z - a ⬝ᵥ z) →
      a ⬝ᵥ (D *ᵥ Y) ≤ b ⬝ᵥ (D *ᵥ Y) := by
    intro b hb hc
    rw [dotProduct_mulVec, dotProduct_mulVec, ha]
    apply hmin
    constructor
    · intro x hx
      rw [pullback_eval]
      exact hb _ ⟨x, rfl⟩ hx
    · intro z
      have he := hc (D *ᵥ z) (by rw [realVec_mulVec]; exact ⟨_, rfl⟩)
      rw [dotProduct_mulVec, dotProduct_mulVec, ha] at he
      have hh := hH.2 z
      omega
  have hr : ∀ q, Circuit (columns D) q → 0 ≤ q → (a ⬝ᵥ q) % 3 ≠ 2 := by
    intro q hq hp
    obtain ⟨r, rfl⟩ := h.lift hq.elementary.mem
    have ex := hex r ⟨hq, hp⟩
    unfold TargetResidue at ex
    rw [dotProduct_mulVec, ha]
    have := hH.2 r
    omega
  have ht : UnitSpace (orth (columns D)) := by
    rw [orth_columns_eq_null]
    exact UnitSpace.of_null htu.transpose
  obtain ⟨I, he, hl, _⟩ := minimizing_sites (UnitSpace.of_columns htu) ht
    (fun i ↦ (hY i).1) (fun i ↦ (hY i).2) a hn hm hr
  refine ⟨I, ?_, fun i hi ↦ ?_⟩
  · ext j
    have e := he (realMat D *ᵥ Pi.single j 1) ⟨_, rfl⟩
    rw [← pullback_eval, ha, dotProduct_single_one, mulVec_single_one] at e
    rw [Finset.sum_apply]
    simp only [col_apply, realMat, realVec_apply, Matrix.map_apply, Int.coe_castRingHom] at e
    simp only [row_apply]
    exact_mod_cast e
  · obtain ⟨q, hq, hp, hiq, hj⟩ := hl i hi
    obtain ⟨r, rfl⟩ := h.lift hq.elementary.mem
    exact ⟨r, ⟨hq, hp⟩, hiq, hj⟩

/-- Part (c) follows by testing a linear relation on each individual lift. -/
theorem display_independent {I : Finset ι}
    (hl : ∀ i ∈ I, ∃ r, PositionRay D r ∧ (D *ᵥ r) i = 1 ∧
      ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0) :
    LinearIndependent ℝ (fun i : I ↦ realMat D i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a h i
  obtain ⟨r, _, hi, hj⟩ := hl i.val i.property
  have ev (j : I) : realMat D j.val ⬝ᵥ realVec r = ((D *ᵥ r) j.val : ℝ) := by
    change (realMat D *ᵥ realVec r) j.val = _
    rw [← realVec_mulVec, realVec_apply]
  have h' := congrArg (fun w : Fin n → ℝ ↦ realVec r ⬝ᵥ w) h
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h'
  rw [sum_eq_single i] at h'
  · rw [dotProduct_comm, ev, hi] at h'
    simpa using h'
  · intro j _ hji
    rw [dotProduct_comm, ev, hj _ j.property (fun e ↦ hji (Subtype.ext e))]
    simp
  · simp

/-- An integral decomposition counts repeated rays in the same multiset
convention as Theorem 5.1. -/
theorem charged_multiset {H : Fin n → ℤ} (hH : AdmissibleHeight D γ H)
    {s : Multiset (Fin n → ℤ)} (hs : ∀ r ∈ s, PositionRay D r) :
    ((s.filter (Charged γ)).card : ℤ) ≤ H ⬝ᵥ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hp := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hn := hH.1 _ (hs r (Multiset.mem_cons_self _ _)).nonneg
    rw [realVec_dot] at hn
    have hh : 0 ≤ H ⬝ᵥ r := by exact_mod_cast hn
    rw [Multiset.sum_cons, dotProduct_add]
    by_cases hc : Charged γ r
    · rw [Multiset.filter_cons_of_pos _ hc, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      unfold Charged at hc
      have := hH.2 r
      omega
    · rw [Multiset.filter_cons_of_neg _ hc]
      omega

/-- Lemma 5.3 (lem:sites), including attainment and all five clauses.
The quantitative bound in (e) implies the stated divergence. -/
theorem minimizing_display (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {Y : Fin n → ℤ} {B : ℤ} (hY : ∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ B)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r) :
    (∃ H, AdmissibleHeight D γ H ∧ ∀ a, AdmissibleHeight D γ a → H ⬝ᵥ Y ≤ a ⬝ᵥ Y) ∧
    ∀ H, AdmissibleHeight D γ H → (∀ a, AdmissibleHeight D γ a → H ⬝ᵥ Y ≤ a ⬝ᵥ Y) →
      ∃ I : Finset ι, H = ∑ i ∈ I, D.row i ∧
        (∀ i ∈ I, ∃ r, PositionRay D r ∧ (D *ᵥ r) i = 1 ∧
          ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0) ∧
        LinearIndependent ℝ (fun i : I ↦ realMat D i.val) ∧
        (∀ r, PositionRay D r → (H ⬝ᵥ r) % 3 = 0 ∨ (H ⬝ᵥ r) % 3 = 1) ∧
        ∀ s : Multiset (Fin n → ℤ), (∀ r ∈ s, PositionRay D r) → s.sum = Y →
          ((s.filter (Charged γ)).card : ℤ) ≤ B * I.card := by
  constructor
  · apply minimum_exists h
    rw [← realVec_mulVec]
    intro i
    change (0 : ℝ) ≤ ((D *ᵥ Y) i : ℝ)
    exact_mod_cast (le_trans (by decide : (0 : ℤ) ≤ 1) (hY i).1)
  intro H hH hm
  obtain ⟨I, he, hl⟩ := display_of_minimum h htu hY hex hH hm
  refine ⟨I, he, hl, display_independent hl, ?_, ?_⟩
  · intro r hr
    have hx := hex r hr
    unfold TargetResidue at hx
    have := hH.2 r
    omega
  · intro s hs hy
    apply (charged_multiset hH hs).trans
    rw [hy, he, dotProduct_comm, dotProduct_sum]
    calc
      _ ≤ ∑ _i ∈ I, B := sum_le_sum fun i _ ↦ by rw [dotProduct_comm]; exact (hY i).2
      _ = B * I.card := by simp [mul_comm]

end GroupOptimization.TrimodularIP.Sites

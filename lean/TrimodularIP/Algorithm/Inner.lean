import TrimodularIP.Algorithm.Probe
import TrimodularIP.Representatives.Representative

/-!
# Lemma 3.4 · Inner price search at a denominator-three vertex

The algorithm is expressed in terms of verified subroutine answers.
The parameter T is the trial value. The correctness of its separators
is independent of the true charged-weight constant.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Margin
open scoped Classical

variable {ι κ δ : Type} [Fintype ι] [Fintype κ] [Fintype δ] {n T : ℕ}
  {X : UnitBox ι n} {u v z : Fin n → ℝ} {ℓ γ w : Fin n → ℤ} {t : ℤ}
  {B : Matrix (Fin n) (Fin n) ℤ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}
  {D : Matrix δ (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}

theorem Coordinates.rational_positions
    {D : Matrix (X.Tight v) (Fin n) ℤ} {p : ℤ} (h : X.Coordinates v B D w p)
    {a : Fin n → ℚ} (ha : toReal a = u) :
    ∃ x : X.Tight v → ℚ, toReal x = realMat D *ᵥ coordinatesOf B v u := by
  let b : ι → ℚ := fun i ↦ X.a i + ∑ j, (X.Q i j : ℚ) * a j
  have hb (i) : (b i : ℝ) = X.slack u i := by
    simp [b,slack,← ha,toReal,mulVec,dotProduct,realMat]
  refine ⟨fun i ↦ if X.slack v i.val = 0 then b i.val else 1 - b i.val,?_⟩
  ext i
  rw [h.position]
  unfold toReal
  by_cases h0 : X.slack v i.val = 0 <;> simp [h0,hb]

def innerTrial (D : Matrix δ (Fin n) ℤ) (x : δ → ℚ) (T : ℕ)
    (lp : ∀ y, (priceDisplay x T).shadow.Certificate y)
    (solve : LabelCalls δ n) (fallback : (δ → ℚ) → Outer ι n) :=
  (priceDisplay x T).search lp (probe D solve fallback)

theorem innerTrial_spec (hm : MassRows D F γ) (hz : InQ3 D F z)
    (hl : ConePrice D L) (hlz : L z ≤ 2)
    (hy : ∀ y : Fin n → ℤ, InQ3 D F (realVec y) → TargetResidue γ y →
      L (realVec y) ≤ 1 → ∃ x, X.Qualifies ℓ t x)
    {x : δ → ℚ} (hx : toReal x = realMat D *ᵥ z)
    (lp : ∀ y, (priceDisplay x T).shadow.Certificate y) {solve fallback}
    (ho : ∀ a, toReal a ∈ (priceDisplay x T).feasible →
      Sound {c | Prices D γ z T c} (X.PointOrCut u ℓ t) a (probe D solve fallback a)) :
    X.InnerAnswer u ℓ t D γ z T (innerTrial D x T lp solve fallback) := by
  obtain ⟨j,_⟩ := hm.nonzero
  obtain ⟨i,_⟩ := hm.identityRows j
  have _ : Nonempty δ := ⟨i⟩
  have box (c) (hc : c ∈ (priceDisplay x T).feasible) (i : δ) : 0 ≤ c i ∧ c i ≤ 1 := by
    obtain ⟨hn,hu,_⟩ := (priceDisplay_iff _).mp hc
    exact ⟨hn i,hu i⟩
  have sub : {c | Prices D γ z T c} ⊆ (priceDisplay x T).feasible := by
    intro c hc
    change Prices D γ z T c at hc
    exact (priceDisplay_iff _).mpr ⟨hc.lower,hc.upper,by rw [hx]; exact hc.budget⟩
  have hs := (priceDisplay x T).search_spec box sub lp ho
  unfold innerTrial
  cases e : (priceDisplay x T).search lp (probe D solve fallback) with
  | some b => rw [e] at hs; exact hs
  | none =>
    rw [e] at hs
    have he : {c | Prices D γ z T c} = ∅ := hs
    have hempty : ¬∃ c, Prices D γ z T c := by
      rintro ⟨c,hc⟩
      have hh : c ∈ {c | Prices D γ z T c} := hc
      rw [he] at hh
      exact hh
    refine ⟨hempty,fun R hR hRT ↦ ?_⟩
    obtain ⟨y,hq,hr,hc⟩ := hR.exists_target hm hz hl hlz hRT hempty
    exact hy y hq hr hc

/-- Lemma 3.4, mathematical algorithm and its three-way guarantee. The
polynomial binary machine realization is separate. No ordering between
the trial T and the true bound is needed as an input. -/
theorem innerPriceSearch
    (hf : Full X.Q) (hminor : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    {D : Matrix (X.Tight v) (Fin n) ℤ} (h : X.Coordinates v B D w 3)
    (ht : ChartTest B v w 3 γ) (hu : X.Feasible u)
    {a : Fin n → ℚ} (ha : toReal a = u)
    {F : Matrix κ (Fin n) ℝ} (hm : MassRows D F γ)
    (hz : InQ3 D F (coordinatesOf B v u))
    (hl : ConePrice D L) (hlz : L (coordinatesOf B v u) ≤ 2)
    (hy : ∀ y : Fin n → ℤ, InQ3 D F (realVec y) → TargetResidue γ y →
      L (realVec y) ≤ 1 → ∃ x, X.Qualifies ℓ t x) (T : ℕ) :
    ∃ b, X.InnerAnswer u ℓ t D γ (coordinatesOf B v u) T b := by
  obtain ⟨x,hx⟩ := h.rational_positions ha
  obtain ⟨j,_⟩ := hm.nonzero
  obtain ⟨i,_⟩ := hm.identityRows j
  have _ : Nonempty (X.Tight v) := ⟨i⟩
  have h0 : (0 : X.Tight v → ℝ) ∈ (priceDisplay x T).feasible :=
    (priceDisplay_iff _).mpr ⟨le_rfl,fun _ ↦ zero_le_one,by simp⟩
  obtain ⟨lp⟩ := (priceDisplay x T).solvers ⟨0,h0⟩
  obtain ⟨solve,fallback,_,ho⟩ :=
    probe_exists Representatives.representativeFromSplit hf hminor h ht hu hm hx T ℓ t
  exact ⟨_,innerTrial_spec hm hz hl hlz hy hx lp ho⟩

end GroupOptimization.TrimodularIP.UnitBox

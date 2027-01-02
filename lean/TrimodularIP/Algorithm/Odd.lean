import TrimodularIP.Algorithm.AllTight
import TrimodularIP.Algorithm.ChargedLabel
import TrimodularIP.Algorithm.PriceRows

/-!
# Minimum odd label, with the fewest-ones tie break (Lemma 3.5, Case 1)
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {u v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H y r ℓ : Fin n → ℤ} {t : ℤ} {b : X.Tight v → ℝ}

theorem odd_mod (ht : ChartTest B v w 2 H) :
    H ⬝ᵥ r ≡ -(H ⬝ᵥ w) [ZMOD 2] ↔ ¬ (2:ℤ) ∣ H ⬝ᵥ r := by
  have := ht.nonzero
  rw [Int.modEq_iff_dvd]
  omega

theorem odd_summand (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H)
    (hy : (X.vertexLabel v D w H 2).Feasible y) :
    ∃ r, PositionRay D r ∧ (X.vertexLabel v D w H 2).Feasible r ∧ D *ᵥ r ≤ D *ᵥ y := by
  obtain ⟨r,hr,hc,hle⟩ := charged_summand h.identity h.tu hy.lower
    ((odd_mod ht).mp hy.residue)
  refine ⟨r,hr,⟨hr.2,fun i ↦ (hle i).trans (hy.upper i),?_,(odd_mod ht).mpr hc⟩,hle⟩
  exact fun i hi ↦ le_antisymm ((hle i).trans_eq (hy.vanish i hi)) (hr.2 i)

theorem price_mono (hb : 0 ≤ b) (hle : D *ᵥ r ≤ D *ᵥ y) :
    b ⬝ᵥ realVec (D *ᵥ r) ≤ b ⬝ᵥ realVec (D *ᵥ y) := by
  apply dotProduct_le_dotProduct_of_nonneg_left _ hb
  intro i
  rw [realVec_apply,realVec_apply]
  exact_mod_cast hle i

/-- A proper charged summand with the same cost would have smaller weight. -/
theorem odd_minimum_ray (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H)
    (hb : 0 ≤ b) (hy : (X.vertexLabel v D w H 2).Answer b (some y)) :
    PositionRay D y := by
  obtain ⟨r,hr,hf,hle⟩ := odd_summand h ht hy.1
  obtain ⟨hc,hw⟩ := hy.2 r hf
  have hsame := hc.antisymm (price_mono hb hle)
  have hweight : (∑ i, (D *ᵥ y) i) ≤ ∑ i, (D *ᵥ r) i := hw hsame
  have he : D *ᵥ r = D *ᵥ y := by
    by_contra hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hlt := sum_lt_sum (s := univ) (f := D *ᵥ r) (g := D *ᵥ y)
      (fun j _ ↦ hle j) ⟨i,mem_univ _,(hle i).lt_of_ne hi⟩
    exact hlt.not_ge hweight
  rwa [← h.identity.int_injective he]

theorem odd_label_or_fixed (h : X.Coordinates v B D w 2)
    (ht : ChartTest B v w 2 H) (hr : PositionRay D r) (hc : ¬ (2:ℤ) ∣ H ⬝ᵥ r) :
    (X.vertexLabel v D w H 2).Feasible r ∨ ∃ i ∈ X.fixedAt v, (D *ᵥ r) i = 1 := by
  by_cases hf : ∀ i ∈ X.fixedAt v, (D *ᵥ r) i = 0
  · exact Or.inl ⟨hr.2,fun i ↦ show (D *ᵥ r) i ≤ 1 from by
      rcases hr.binary h.tu i with he|he <;> omega,
      hf,(odd_mod ht).mpr hc⟩
  push Not at hf
  obtain ⟨i,hi,hn⟩ := hf
  exact Or.inr ⟨i,hi,(hr.binary h.tu i).resolve_left hn⟩

end GroupOptimization.TrimodularIP.UnitBox

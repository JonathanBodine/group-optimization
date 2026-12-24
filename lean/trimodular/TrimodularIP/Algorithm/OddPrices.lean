import TrimodularIP.Algorithm.Odd
import TrimodularIP.Representatives.Representative

/-!
# Small gap at denominator two (Lemma 3.5, Case 1)

A ray violating a fixed equality pays at a fixed position. Otherwise
its cost is at least the minimum odd loss. The resulting price row can
be used for every rational query of the outer loop.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {u v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H y r ℓ : Fin n → ℤ} {t : ℤ} {b : X.Tight v → ℝ} {δ : ℝ}

/-- Every fixed position has price one. -/
def oddPrices (X : UnitBox ι n) (v : Fin n → ℝ) (b : X.Tight v → ℝ) (δ : ℝ) :
    X.Tight v → ℝ := fun i ↦ (if i ∈ X.fixedAt v then 1 else 0) + δ⁻¹ * b i

omit [Fintype ι] in
theorem oddPrices_nn (hb : 0 ≤ b) (hd : 0 < δ) : 0 ≤ X.oddPrices v b δ := by
  intro i
  exact add_nonneg (by split <;> norm_num) (mul_nonneg (by positivity) (hb i))

theorem oddPrices_eval {z : X.Tight v → ℝ} (hf : ∀ i ∈ X.fixedAt v, z i = 0) :
    X.oddPrices v b δ ⬝ᵥ z = δ⁻¹ * (b ⬝ᵥ z) := by
  rw [dotProduct,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ X.fixedAt v
  · simp [hf i hi]
  · simp [oddPrices,hi,mul_assoc]

theorem oddPrices_pay (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H)
    (hb : X.OptimalPrices v ℓ b) (hy : (X.vertexLabel v D w H 2).Answer b (some y))
    (hd : 0 < b ⬝ᵥ realVec (D *ᵥ y))
    (r) (hr : PositionRay D r) (hc : ¬ (2:ℤ) ∣ H ⬝ᵥ r) :
    1 ≤ X.oddPrices v b (b ⬝ᵥ realVec (D *ᵥ y)) ⬝ᵥ realVec (D *ᵥ r) := by
  rcases odd_label_or_fixed h ht hr hc with hf | ⟨i,hi,he⟩
  · rw [oddPrices_eval]
    · rw [le_inv_mul_iff₀ hd,mul_one]
      exact (hy.2 _ hf).1
    · intro i hi
      have h0 : (D *ᵥ r) i = 0 := hf.vanish _ hi
      simp [h0]
  · refine le_trans ?_ (single_le_sum (s := univ) (fun j _ ↦
      mul_nonneg (oddPrices_nn hb.lower hd j) (show 0 ≤ realVec (D *ᵥ r) j by
        rw [realVec_apply]; exact_mod_cast (show 0 ≤ (D *ᵥ r) j from hr.2 j))) (mem_univ i))
    simp [oddPrices,he,hi,hb.fixed i hi]

theorem oddPrices_budget (hv : X.Feasible v) (h : X.Coordinates v B D w 2)
    (hb : X.OptimalPrices v ℓ b) (hu : X.Feasible u) (ht : (t:ℝ) ≤ realVec ℓ ⬝ᵥ u)
    (hd : 0 < δ) (hg : gap ℓ t v ≤ 2 * δ) :
    X.oddPrices v b δ ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u) ≤ 2 := by
  rw [oddPrices_eval]
  · rw [inv_mul_le_iff₀ hd,mul_comm]
    exact (hb.gap_bound h hu ht).trans hg
  · intro i hi
    rw [h.position,ite_eq_left (hv.2 _ hi),hu.2 _ hi]

/-- Put the test H on the identity rows in position space. -/
theorem Coordinates.row_on_positions (h : X.Coordinates v B D w 2) (H : Fin n → ℤ) :
    ∃ a : X.Tight v → ℤ, ∀ y, a ⬝ᵥ (D *ᵥ y) = H ⬝ᵥ y := by
  choose I hI using h.identity.integral
  refine ⟨∑ i, Pi.single (I i) (H i),fun y ↦ ?_⟩
  rw [sum_dotProduct]
  exact sum_congr rfl fun i _ ↦ by rw [single_dotProduct,hI]

theorem small_gap (hf : Full X.Q) (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (hv : X.Feasible v) (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H)
    (hc : ∀ r : Fin n → ℤ, Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3)
    (hb : X.OptimalPrices v ℓ b) (hy : (X.vertexLabel v D w H 2).Answer b (some y))
    (hd : 0 < b ⬝ᵥ realVec (D *ᵥ y)) (hg : gap ℓ t v ≤ 2 * (b ⬝ᵥ realVec (D *ᵥ y)))
    (hu : X.Feasible u) (htu : (t:ℝ) ≤ realVec ℓ ⬝ᵥ u) :
    ∃ a, X.PointOrCut u ℓ t a := by
  obtain ⟨a,ha⟩ := h.row_on_positions H
  have hbound (q) (hq : Circuit (columns D) q) : |a ⬝ᵥ q| ≤ 3 := by
    obtain ⟨r,rfl⟩ := (h.identity.empty h.tu).lift hq.elementary.mem
    rw [ha]
    exact hc r hq
  have hbudget := oddPrices_budget hv h hb hu htu hd hg
  obtain ⟨J,μ,hclose⟩ := Coordinates.priced_rows (K := 2340)
    Representatives.representativeFromSplit h ht hu hbound (fun r ↦ by rw [ha])
    (oddPrices_nn hb.lower hd) (oddPrices_pay h ht hb hy hd)
    (by push_cast; linarith)
  exact hclose.search hf hm ℓ t

end GroupOptimization.TrimodularIP.UnitBox

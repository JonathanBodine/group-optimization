import TrimodularIP.Algorithm.PositionCost
import TrimodularIP.Algorithm.BitSearch
import TrimodularIP.Negative.Chart
import TrimodularIP.Representatives.FromSplit
import TrimodularIP.Sites.Support

/-!
# From covering prices to the bit search

A single implication handles the price bound in Lemma 3.4 and the odd
case of Lemma 3.5. The row on positions may agree with the chart test
only modulo p. Its absolute circuit bound must hold over the integers.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Representatives Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {n K : ℕ} {X : UnitBox ι n} {v u : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {p : ℤ} {w H : Fin n → ℤ} {a : X.Tight v → ℤ} {c : X.Tight v → ℝ}

theorem Coordinates.test_of_thirds (h : X.Coordinates v B D w 3)
    (he : ∀ y : Fin n → ℤ, IntegralPoint (v + (realMat B)⁻¹ *ᵥ realVec y) ↔ TargetResidue H y) :
    ChartTest B v w 3 H := by
  have hn := det_isUnit (show B.det ≠ 0 from abs_pos.mp (h.det.trans_gt h.denom.1))
  have aux (x : Fin n → ℤ) : (3 : ℤ) ∣ H ⬝ᵥ (B *ᵥ x) - H ⬝ᵥ w - 2 := by
    rw [← dotProduct_sub]
    apply (he _).mp
    refine ⟨x,?_⟩
    have hs : realVec (B *ᵥ x - w) = realMat B *ᵥ realVec x - realVec w := by
      rw [← realVec_mulVec]
      ext; simp
    rw [hs,← h.origin,mulVec_sub,mulVec_mulVec,mulVec_mulVec,
      nonsing_inv_mul _ hn, one_mulVec,one_mulVec,add_sub_cancel]
  have hz := aux 0
  rw [mulVec_zero,dotProduct_zero] at hz
  exact chart_congruence h.prime h.det h.origin (fun x ↦ by have := aux x; omega) (by omega)

theorem Coordinates.priced_rows (hs : RepresentativeFromSplit)
    (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H) (hu : X.Feasible u)
    (hb : ∀ q, Circuit (columns D) q → |a ⬝ᵥ q| ≤ 3)
    (he : ∀ y, a ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p])
    (hc : 0 ≤ c) (hpay : ∀ r, PositionRay D r → ¬ p ∣ H ⬝ᵥ r → 1 ≤ c ⬝ᵥ realVec (D *ᵥ r))
    (hbudget : 1170 * (c ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u)) ≤ (K : ℝ)) :
    ∃ J μ, X.CloseRows u K J p μ := by
  have pp : p.toNat = 2 ∨ p.toNat = 3 := by have := h.prime; omega
  have eq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg h.denom.1.le
  have cov : Covers (columns D) p.toNat a c 1 := by
    intro q hq hnn hch
    rw [eq] at hch
    obtain ⟨r,rfl⟩ := (h.identity.empty h.tu).lift hq.elementary.mem
    exact hpay r ⟨hq,hnn⟩ (fun hd ↦ hch ((he r).dvd_iff.mpr hd))
  obtain ⟨b,he',hcost⟩ := congruenceRepresentative hs (UnitSpace.of_columns h.tu) pp hb
    ⟨_,rfl⟩ (h.bounds hu).1 hc cov
  have hcong (y) : b ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p] := by
    have hy := he' (D *ᵥ y) (by rw [realVec_mulVec]; exact ⟨_,rfl⟩)
    rw [eq] at hy
    exact hy.trans (he y)
  obtain ⟨b',hb'⟩ := select_support h ht hu hcong (hcost.trans hbudget)
  exact ⟨_,_,hb'⟩

theorem Coordinates.rows_three (hs : RepresentativeFromSplit)
    (h : X.Coordinates v B D w 3) (ht : ChartTest B v w 3 H) (hu : X.Feasible u)
    {κ : Type} {F : Matrix κ (Fin n) ℝ} (hm : MassRows D F H)
    (hc : 0 ≤ c) (hpay : ∀ r, PositionRay D r → Charged H r → 1 ≤ c ⬝ᵥ realVec (D *ᵥ r))
    (hbudget : 1170 * (c ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u)) ≤ (K : ℝ)) :
    ∃ J μ, X.CloseRows u K J 3 μ := by
  obtain ⟨i⟩ := hm.loose
  obtain ⟨g,hg⟩ := Negative.gain_row hm i
  apply Coordinates.priced_rows hs h ht hu (Negative.signed_bound hm i hg) _ hc hpay hbudget
  intro y
  obtain ⟨k,hk⟩ := residue_eval hm.rounding y i
  have he := hg (realVec y)
  rw [← realVec_mulVec,realVec_dot,gain,hk] at he
  have eq : g ⬝ᵥ (D *ᵥ y) = H ⬝ᵥ y + 3*k := by exact_mod_cast he
  rw [Int.modEq_iff_dvd,eq]
  omega

theorem CloseRows.search (h : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    {J : Finset ι} {μ : ι → ℤ} (hr : X.CloseRows u K J p μ)
    (ℓ : Fin n → ℤ) (t : ℤ) : ∃ b, X.PointOrCut u ℓ t b := by
  obtain ⟨solve,hsolve⟩ := all_faces_exist h ℓ J
  exact ⟨_,enumerateBits_spec hm hr hsolve t⟩

end GroupOptimization.TrimodularIP.UnitBox

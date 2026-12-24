import TrimodularIP.Representatives.TwoColumns

/-!
# Opposite sign ratios in a TU kernel (Lemma 4.4)

The preceding pivot argument gives columns q,u,v on a coordinate
restriction. In coordinates A,B,C the resulting vector is
A q + (C+B) u − (C+A) v. The two exclusive positions supply opposite
corners and the two basis positions supply the other two. The circuit
bound classifies every remaining row without a separate extremal bound.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites Module

variable {ι κ : Type} {V : Submodule ℝ (ι → ℝ)} {a b : ι}

/-- The parameter order is (a, b, c). -/
abbrev Triple := Fin 3 → ℝ

/-- A coordinate of a parametrization is the indicated row up to one
fixed orientation for all parameter values. -/
def SignedCopy (P : Triple →ₗ[ℝ] (ι → ℝ)) (i : ι) (f : Triple → ℝ) : Prop :=
  (∀ t, P t i = f t) ∨ (∀ t, P t i = -f t)

/-- The complete coordinate description in Lemma 4.4. All four corners
occur. No other rows except for zero and copies of a or b are permitted. -/
structure SquareChart (V : Submodule ℝ (ι → ℝ)) (a b : ι)
    (P : Triple →ₗ[ℝ] (ι → ℝ)) : Prop where
  inj : Injective P
  onto : LinearMap.range P = V
  left : ∀ t, P t a = t 0
  right : ∀ t, P t b = t 1
  rows : ∀ i, (∀ t, P t i = 0) ∨
    SignedCopy P i (fun t ↦ t 0) ∨ SignedCopy P i (fun t ↦ t 1) ∨
    SignedCopy P i (fun t ↦ t 2) ∨ SignedCopy P i (fun t ↦ t 2 + t 0) ∨
    SignedCopy P i (fun t ↦ t 2 + t 1) ∨ SignedCopy P i (fun t ↦ t 2 + t 0 + t 1)
  corner00 : ∃ i, SignedCopy P i (fun t ↦ t 2)
  corner10 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 0)
  corner01 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 1)
  corner11 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 0 + t 1)

theorem SquareChart.dimension {P : Triple →ₗ[ℝ] (ι → ℝ)}
    (h : SquareChart V a b P) : finrank ℝ V = 3 := by
  rw [← h.onto, LinearMap.finrank_range_of_inj h.inj, Module.finrank_pi, Fintype.card_fin]

private theorem signed_of_factor {P : Triple →ₗ[ℝ] (ι → ℝ)} {i : ι} {f : Triple → ℝ}
    (m : ℤ) (h : |m| ≤ 1) (hn : m ≠ 0)
    (he : ∀ t, P t i = (m : ℝ) * f t) : SignedCopy P i f := by
  have hb := abs_le.mp h
  rcases (show m = 1 ∨ m = -1 by omega) with e | e
  · exact .inl (by simpa [e] using he)
  · exact .inr (by simpa [e] using he)

variable [Fintype ι]

namespace ReducedPair.Cross

variable (w : Cross V a b)

/-- Reparametrize the three independent columns by a, b, c. -/
def chart : Triple →ₗ[ℝ] (ι → ℝ) where
  toFun t := t 0 • realVec w.q + (t 2 + t 1) • realVec w.u + (-(t 2 + t 0)) • realVec w.v
  map_add' s t := by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' c t := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem chart_apply (t : Triple) (i : ι) :
    w.chart t i = t 0 * w.q i + (t 2 + t 1) * w.u i + (-(t 2 + t 0)) * w.v i := rfl

theorem left_eq (t : Triple) : w.chart t a = t 0 := by
  simp [chart_apply, w.pair.qa, w.left.zero, w.right.zero]

theorem right_eq (t : Triple) : w.chart t b = t 1 := by
  simp only [chart_apply, w.pair.qb, w.left.one, w.right.one, Int.cast_one]
  ring

theorem zero_corner (t : Triple) : w.chart t w.y = -(w.q w.y : ℝ) * t 2 := by
  simp only [chart_apply, w.uy, w.vy, Int.cast_zero]
  ring

theorem chart_injective : Injective w.chart := by
  intro t u h
  have h₀ : t 0 = u 0 := by simpa only [w.left_eq] using congrFun h a
  have h₁ : t 1 = u 1 := by simpa only [w.right_eq] using congrFun h b
  have h₂ : t 2 = u 2 := by
    have hy : (w.q w.y : ℝ) ≠ 0 := by exact_mod_cast w.hy.1
    apply mul_left_cancel₀ (neg_ne_zero.mpr hy)
    simpa only [w.zero_corner] using congrFun h w.y
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem chart_range : LinearMap.range w.chart = V := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact V.add_mem (V.add_mem (V.smul_mem _ w.pair.first.elementary.mem)
      (V.smul_mem _ w.left.col.mem)) (V.smul_mem _ w.right.col.mem)
  · intro z hz
    obtain ⟨s, t, he⟩ := w.span hz
    refine ⟨![z a, z a + s + t, -t - z a], ?_⟩
    change z a • realVec w.q + ((-t - z a) + (z a + s + t)) • realVec w.u +
      (-(-t - z a + z a)) • realVec w.v = z
    rw [show -t - z a + (z a + s + t) = s by ring, show -(-t - z a + z a) = t by ring]
    exact he.symm

/-- Both off-pivot coefficients cannot be nonzero at a zero of q. -/
theorem zero_entry (hV : UnitSpace V) (i : ι) (hz : w.q i = 0) :
    w.u i = 0 ∨ w.v i = 0 := by
  by_contra! no
  have hr : w.r i ≠ 0 := (w.pair.full _ w.left.col.circ no.1).resolve_left (fun hh ↦ hh hz)
  have hn := w.pivot_active i hz hr
  have hu := abs_le.mp (hV.unit _ w.left.col.circ i)
  have hv := abs_le.mp (hV.unit _ w.right.col.circ i)
  have hb := abs_le.mp (hV.unit _ w.doublePivot i)
  simp only [Pi.sub_apply, hz] at hn hb
  omega

theorem square (hV : UnitSpace V) : SquareChart V a b w.chart := by
  refine ⟨w.chart_injective, w.chart_range, w.left_eq, w.right_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : w.q i = 0
    · by_cases hu : w.u i = 0
      · by_cases hv : w.v i = 0
        · exact .inl fun t ↦ by simp [w.chart_apply, hi, hu, hv]
        · right; right; right; right; left
          refine signed_of_factor (-(w.v i)) (by simpa using hV.unit _ w.right.col.circ i)
            (neg_ne_zero.mpr hv) fun t ↦ ?_
          simp only [w.chart_apply, hi, hu, Int.cast_zero, Int.cast_neg]
          ring
      · have hv := (w.zero_entry hV i hi).resolve_left hu
        right; right; right; right; right; left
        refine signed_of_factor (w.u i) (hV.unit _ w.left.col.circ i) hu fun t ↦ ?_
        simp only [w.chart_apply, hi, hv, Int.cast_zero]
        ring
    · have bound := hV.unit _ w.pair.first i
      rcases w.left.entry i hi with hu | hu <;> rcases w.right.entry i hi with hv | hv
      · right; left
        refine signed_of_factor (w.q i) bound hi fun t ↦ ?_
        simp only [w.chart_apply, hu, hv, Int.cast_zero]
        ring
      · right; right; right; left
        refine signed_of_factor (-(w.q i)) (by simpa using bound) (neg_ne_zero.mpr hi) fun t ↦ ?_
        simp only [w.chart_apply, hu, hv, Int.cast_zero, Int.cast_neg]
        ring
      · right; right; right; right; right; right
        refine signed_of_factor (w.q i) bound hi fun t ↦ ?_
        simp only [w.chart_apply, hu, hv, Int.cast_zero]
        ring
      · right; right; left
        refine signed_of_factor (w.q i) bound hi fun t ↦ ?_
        simp only [w.chart_apply, hu, hv]
        ring
  · refine ⟨w.y, signed_of_factor (-(w.q w.y)) ?_ (neg_ne_zero.mpr w.hy.1) ?_⟩
    · simpa using hV.unit _ w.pair.first w.y
    · simpa using w.zero_corner
  · refine ⟨w.k, signed_of_factor (-(w.v w.k)) ?_ (neg_ne_zero.mpr w.right.col.nz) ?_⟩
    · simpa using hV.unit _ w.right.col.circ w.k
    · intro t
      simp only [w.chart_apply, w.hz _ w.hk, w.at_k, Int.cast_zero, Int.cast_neg]
      ring
  · refine ⟨w.j, signed_of_factor (w.u w.j) (hV.unit _ w.left.col.circ w.j) w.left.col.nz ?_⟩
    intro t
    simp only [w.chart_apply, w.hz _ w.hj, w.at_j, Int.cast_zero]
    ring
  · refine ⟨w.x, signed_of_factor (w.q w.x) (hV.unit _ w.pair.first w.x) w.hx.1 ?_⟩
    intro t
    simp only [w.chart_apply, w.ux, w.vx, Int.cast_zero]
    ring

end ReducedPair.Cross

theorem squareRestriction {q r : ι → ℤ} (hV : UnitSpace V)
    (hq : Circuit V q) (hr : Circuit V r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ S : Set ι, a ∈ S ∧ b ∈ S ∧ finrank ℝ (inside V S) = 3 ∧
      ∃ P, SquareChart (inside V S) a b P := by
  obtain ⟨S, ha, hb, _, _, h⟩ := minimalRestriction hV hq hr hp hn
  have hv := unit_inside hV S
  obtain ⟨w⟩ := h.cross hv
  exact ⟨S, ha, hb, (w.square hv).dimension, w.chart, w.square hv⟩

/-- Lemma 4.4 (Opposite sign ratios in a TU kernel). Restrict by setting
all coordinates outside S to zero. The parametrization is injective with
image exactly this restriction, whose dimension is three. -/
theorem oppositeSignRatios [Fintype κ] {T : Matrix κ ι ℤ} (hT : T.IsTotallyUnimodular)
    {q r : ι → ℤ} (hq : Circuit (null T) q) (hr : Circuit (null T) r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ S : Set ι, a ∈ S ∧ b ∈ S ∧ finrank ℝ (inside (null T) S) = 3 ∧
      ∃ P, SquareChart (inside (null T) S) a b P :=
  squareRestriction (.of_null hT) hq hr hp hn

end GroupOptimization.TrimodularIP.Representatives

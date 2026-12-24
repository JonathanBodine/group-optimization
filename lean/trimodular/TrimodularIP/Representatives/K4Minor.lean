import TrimodularIP.Representatives.K4

/-!
# The opposite-edge minor in Appendix B.1

The four corners suffice to extract the minor. The row classification
on contracted coordinates plays no role in this extraction.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Function Circuits Sites

variable {ι κ : Type} {V : Submodule ℝ (ι → ℝ)} {a b : ι} {S : Set ι}
  {P : Triple →ₗ[ℝ] (ι → ℝ)}

/-- Six distinguished positions, without a condition on the remaining rows. -/
structure CornerChart (V : Submodule ℝ (ι → ℝ)) (a b : ι)
    (P : Triple →ₗ[ℝ] (ι → ℝ)) : Prop where
  inj : Injective P
  onto : LinearMap.range P = V
  left : ∀ t, P t a = t 0
  right : ∀ t, P t b = t 1
  corner00 : ∃ i, SignedCopy P i (fun t ↦ t 2)
  corner10 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 0)
  corner01 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 1)
  corner11 : ∃ i, SignedCopy P i (fun t ↦ t 2 + t 0 + t 1)

private theorem cornerFactor {P : Triple →ₗ[ℝ] (ι → ℝ)} {i : ι} {f : Triple → ℝ}
    (m : ℤ) (h : |m| ≤ 1) (hn : m ≠ 0)
    (he : ∀ t, P t i = (m : ℝ) * f t) : SignedCopy P i f := by
  have hb := abs_le.mp h
  rcases (show m = 1 ∨ m = -1 by omega) with e | e
  · exact .inl (by simpa [e] using he)
  · exact .inr (by simpa [e] using he)

namespace ReducedPair.Cross

/-- The pivots give all four corners before the remaining rows are classified. -/
theorem corners [Fintype ι] (w : Cross V a b) (hV : UnitSpace V) :
    CornerChart V a b w.chart := by
  refine ⟨w.chart_injective, w.chart_range, w.left_eq, w.right_eq, ?_, ?_, ?_, ?_⟩
  · refine ⟨w.y, cornerFactor (-(w.q w.y)) ?_ (neg_ne_zero.mpr w.hy.1) ?_⟩
    · simpa using hV.unit _ w.pair.first w.y
    · simpa using w.zero_corner
  · refine ⟨w.k, cornerFactor (-(w.v w.k)) ?_ (neg_ne_zero.mpr w.right.col.nz) ?_⟩
    · simpa using hV.unit _ w.right.col.circ w.k
    · intro t
      simp only [w.chart_apply, w.hz _ w.hk, w.at_k, Int.cast_zero, Int.cast_neg]
      ring
  · refine ⟨w.j, cornerFactor (w.u w.j) (hV.unit _ w.left.col.circ w.j) w.left.col.nz ?_⟩
    intro t
    simp only [w.chart_apply, w.hz _ w.hj, w.at_j, Int.cast_zero]
    ring
  · refine ⟨w.x, cornerFactor (w.q w.x) (hV.unit _ w.pair.first w.x) w.hx.1 ?_⟩
    intro t
    simp only [w.chart_apply, w.ux, w.vx, Int.cast_zero]
    ring

end ReducedPair.Cross

/-- Column order a, b, e₁, x, y, e₂ in the basis x, y, b. -/
def k4Equations : Matrix (Fin 3) (Fin 6) ℤ :=
  !![1,0,1,1,0,0; 1,0,0,0,1,1; 1,1,1,0,0,1]

/-- In vertex coordinates the six columns are the oriented edges
03, 12, 02, 01, 23, 13. In particular a and b are opposite edges.
The change of basis has the tree edges 01, 23, 12 as columns. -/
theorem k4_incidence :
    (!![1,0,0; -1,0,1; 0,1,-1; 0,-1,0] : Matrix (Fin 4) (Fin 3) ℤ) * k4Equations =
      !![1,0,1,1,0,0; 0,1,0,-1,0,1; 0,-1,-1,0,1,0; -1,0,0,0,-1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Projection to the six remaining edges, allowing reorientation. -/
def signedProjection (e : Fin 6 ↪ ι) (s : Fin 6 → ℤ) :
    (ι → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z i := s i * z (e i)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def k4Pattern (t : Triple) : Fin 6 → ℝ :=
  ![t 0, t 1, t 2, -(t 2 + t 0), t 2 + t 1, -(t 2 + t 0 + t 1)]

theorem k4Pattern_iff (z : Fin 6 → ℝ) :
    z ∈ null k4Equations ↔ ∃ t, k4Pattern t = z := by
  rw [null, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hz
    have h₀ := congrFun hz 0
    have h₁ := congrFun hz 1
    have h₂ := congrFun hz 2
    simp [realMat, k4Equations, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
    refine ⟨![z 0, z 1, z 2], ?_⟩
    ext i
    fin_cases i <;> simp [k4Pattern] <;> linarith
  · rintro ⟨t, rfl⟩
    ext i
    fin_cases i <;> simp [realMat, k4Equations, mulVec, dotProduct, Fin.sum_univ_succ,
      k4Pattern]
    ring

private theorem orientation {i : ι} {f : Triple → ℝ} (h : SignedCopy P i f) :
    ∃ s : ℤ, |s| = 1 ∧ ∀ t, (s : ℝ) * P t i = f t := by
  rcases h with hh | hh
  · exact ⟨1, by simp, fun t ↦ by simp [hh]⟩
  · exact ⟨-1, by simp, fun t ↦ by simp [hh]⟩

private theorem selectCorners (h : CornerChart V a b P) :
    ∃ (e : Fin 6 → ι) (s : Fin 6 → ℤ), e 0 = a ∧ e 1 = b ∧ s 0 = 1 ∧ s 1 = 1 ∧
      (∀ i, |s i| = 1) ∧ ∀ t i, (s i : ℝ) * P t (e i) = k4Pattern t i := by
  obtain ⟨c, hc⟩ := h.corner00
  obtain ⟨x, hx⟩ := h.corner10
  obtain ⟨y, hy⟩ := h.corner01
  obtain ⟨d, hd⟩ := h.corner11
  obtain ⟨u, hu, eu⟩ := orientation hc
  obtain ⟨v, hv, ev⟩ := orientation hx
  obtain ⟨w, hw, ew⟩ := orientation hy
  obtain ⟨r, hr, er⟩ := orientation hd
  refine ⟨![a,b,c,x,y,d], ![1,1,u,-v,w,-r], rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hv,hw,hr]
  · intro t i
    fin_cases i <;> simp [k4Pattern, h.left, h.right, eu, ev, ew, er]

/-- Delete the complement of S, contract the independent set C = S ∖ range e,
and reorient only edges other than a and b. Independence is expressed by the
absence of nonzero kernel vectors supported on C. -/
theorem CornerChart.k4Minor (h : CornerChart (inside V S) a b P) :
    ∃ (e : Fin 6 ↪ ι) (s : Fin 6 → ℤ), e 0 = a ∧ e 1 = b ∧ Set.range e ⊆ S ∧
      s 0 = 1 ∧ s 1 = 1 ∧ (∀ i, |s i| = 1) ∧
      inside V (S \ Set.range e) = ⊥ ∧
      (inside V S).map (signedProjection e s) = null k4Equations := by
  obtain ⟨f,s,ha,hb,h₀,h₁,hs,hp⟩ := selectCorners h
  let t₀ : Triple := ![1,2,4]
  let d : Fin 6 → ℕ := ![1,2,4,5,6,7]
  have hd (i : Fin 6) : |P t₀ (f i)| = (d i : ℝ) := by
    have he := congrArg abs (hp t₀ i)
    rw [abs_mul, ← Int.cast_abs, hs, Int.cast_one, one_mul] at he
    rw [he]
    fin_cases i <;> norm_num [t₀, k4Pattern, d]
  have hf : Injective f := by
    have hin : ∀ i j, d i = d j → i = j := by decide
    intro i j hij
    apply hin
    exact_mod_cast (show (d i : ℝ) = d j by rw [← hd, ← hd, hij])
  let e : Fin 6 ↪ ι := ⟨f,hf⟩
  have he (t : Triple) : signedProjection e s (P t) = k4Pattern t := funext (hp t)
  have hm (t : Triple) : P t ∈ inside V S := h.onto ▸ LinearMap.mem_range_self P t
  refine ⟨e,s,ha,hb,?_,h₀,h₁,hs,?_,?_⟩
  · rintro _ ⟨i, rfl⟩
    apply (mem_inside.mp (hm t₀)).2
    change P t₀ (f i) ≠ 0
    intro hz
    have hpos : ∀ j, d j ≠ 0 := by decide
    exact hpos i (by simpa [hz] using (hd i).symm)
  · apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨hv, hc⟩ := mem_inside.mp hz
    have hzs : z ∈ inside V S := mem_inside.mpr ⟨hv, fun _ hi ↦ (hc hi).1⟩
    rw [← h.onto] at hzs
    obtain ⟨t, rfl⟩ := hzs
    have hz' (i : Fin 6) : k4Pattern t i = 0 := by
      have hzero : P t (e i) = 0 := by
        by_contra hn
        exact (hc hn).2 ⟨i,rfl⟩
      rw [← he]
      change (s i : ℝ) * P t (e i) = 0
      rw [hzero,mul_zero]
    have ht : t = 0 := by
      ext i
      fin_cases i
      · exact hz' 0
      · exact hz' 1
      · exact hz' 2
    rw [ht,map_zero]
    exact zero_mem _
  · ext z
    rw [k4Pattern_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← h.onto] at hx
      obtain ⟨t,rfl⟩ := hx
      exact ⟨t,(he t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨P t,hm t,he t⟩

theorem SquareChart.k4Minor (h : SquareChart (inside V S) a b P) :
    ∃ (e : Fin 6 ↪ ι) (s : Fin 6 → ℤ), e 0 = a ∧ e 1 = b ∧ Set.range e ⊆ S ∧
      s 0 = 1 ∧ s 1 = 1 ∧ (∀ i, |s i| = 1) ∧
      inside V (S \ Set.range e) = ⊥ ∧
      (inside V S).map (signedProjection e s) = null k4Equations := by
  have hc : CornerChart (inside V S) a b P :=
    ⟨h.inj,h.onto,h.left,h.right,h.corner00,h.corner10,h.corner01,h.corner11⟩
  exact hc.k4Minor

/-- Opposite-edge extraction using the minimal restriction and the pivots alone. -/
theorem oppositeEdgeMinorOfUnit [Fintype ι] (hV : UnitSpace V) {q r : ι → ℤ}
    (hq : Circuit V q) (hr : Circuit V r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ (S : Set ι) (e : Fin 6 ↪ ι) (s : Fin 6 → ℤ),
      e 0 = a ∧ e 1 = b ∧ Set.range e ⊆ S ∧ s 0 = 1 ∧ s 1 = 1 ∧
      (∀ i, |s i| = 1) ∧ inside V (S \ Set.range e) = ⊥ ∧
      (inside V S).map (signedProjection e s) = null k4Equations := by
  obtain ⟨S, _, _, _, _, h⟩ := minimalRestriction hV hq hr hp hn
  have hv := unit_inside hV S
  obtain ⟨w⟩ := h.cross hv
  exact ⟨S, (w.corners hv).k4Minor⟩

/-- The TU-kernel opposite-edge minor assertion of Appendix B.1. -/
theorem oppositeEdgeMinor [Fintype ι] [Fintype κ] {T : Matrix κ ι ℤ}
    (hT : T.IsTotallyUnimodular) {q r : ι → ℤ}
    (hq : Circuit (null T) q) (hr : Circuit (null T) r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ (S : Set ι) (e : Fin 6 ↪ ι) (s : Fin 6 → ℤ),
      e 0 = a ∧ e 1 = b ∧ Set.range e ⊆ S ∧ s 0 = 1 ∧ s 1 = 1 ∧
      (∀ i, |s i| = 1) ∧ inside (null T) (S \ Set.range e) = ⊥ ∧
      (inside (null T) S).map (signedProjection e s) = null k4Equations :=
  oppositeEdgeMinorOfUnit (.of_null hT) hq hr hp hn

end GroupOptimization.TrimodularIP.Representatives


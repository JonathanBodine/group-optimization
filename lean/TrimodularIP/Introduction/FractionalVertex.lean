import TrimodularIP.Algorithm.Frame

/-!
# Tight systems of arbitrary trimodular polyhedra

The introduction, lines 27–39, applies before the reduction to a unit
box. An extreme point of Ax ≤ b already provides a tight basis. The
algebra of a basis in §3 only needs integral evaluations on the selected
rows, so we may apply it to the tight equalities with zero slacks.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Introduction

open Matrix Circuits Filter Topology Finset
open scoped Classical

variable {ι : Type} {n : ℕ} {A : Matrix ι (Fin n) ℤ} {b : ι → ℤ} {v : Fin n → ℝ}

abbrev Active (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (v : Fin n → ℝ) :=
  {i : ι // (realMat A *ᵥ v) i = (b i : ℝ)}

def tightRows (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (v : Fin n → ℝ) :
    Matrix (Active A b v) (Fin n) ℤ := A.submatrix Subtype.val id

variable [Fintype ι]

theorem tightRows_full (hf : realMat A *ᵥ v ≤ realVec b)
    (hv : ∀ d, realMat A *ᵥ (v+d) ≤ realVec b → realMat A *ᵥ (v-d) ≤ realVec b → d = 0) :
    Full (tightRows A b v) := by
  have step (d : Fin n → ℝ) (hd : realMat (tightRows A b v) *ᵥ d = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, realMat A *ᵥ (v + t • d) ≤ realVec b := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : (realMat A *ᵥ v) i ≤ (b i : ℝ) := hf i
    simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realVec_apply]
    rcases hi.eq_or_lt with he|hlt
    · have hz : (realMat A *ᵥ d) i = 0 := congrFun hd ⟨i,he⟩
      exact Eventually.of_forall fun t ↦ by simp [hz,he]
    have ht : Tendsto (fun t : ℝ ↦ (realMat A *ᵥ v) i + t * (realMat A *ᵥ d) i)
        (𝓝 0) (𝓝 ((realMat A *ᵥ v) i)) := by
      have h : Continuous (fun t : ℝ ↦ (realMat A *ᵥ v) i + t * (realMat A *ᵥ d) i) := by
        fun_prop
      simpa [ContinuousAt] using h.continuousAt (x := 0)
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ ht' ↦ le_of_lt ht'
  rw [Full,← mulVec_injective_iff]
  intro x y he
  have hd : realMat (tightRows A b v) *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
  have hn : realMat (tightRows A b v) *ᵥ -(x-y) = 0 := by rw [mulVec_neg,hd,neg_zero]
  have hs := ((step _ hd).and (step _ hn)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨hp,hm⟩,ht⟩ := (hs.and self_mem_nhdsWithin).exists
  rw [smul_neg,← sub_eq_add_neg] at hm
  exact sub_eq_zero.mp ((smul_eq_zero.mp (hv _ hp hm)).resolve_left (show 0 < t from ht).ne')

/-- The congruence is on the absolute coordinates z = Bx. -/
theorem basis_integrality {B : Matrix (Fin n) (Fin n) ℤ} {p : ℤ} {H u : Fin n → ℤ}
    (hc : ChartTest B v u p H) (hp : p = 2 ∨ p = 3) (he : |B.det| = p)
    (z : Fin n → ℤ) :
    (IntegralPoint ((realMat B)⁻¹ *ᵥ realVec z) ↔ ∃ x, B *ᵥ x = z) ∧
    ((∃ x, B *ᵥ x = z) ↔ p ∣ H ⬝ᵥ z) := by
  have hB : B.det ≠ 0 := abs_pos.mp (by omega)
  have hn : ∃ i, ¬ p ∣ H i := by
    by_contra! h
    exact hc.nonzero (dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (h i) (u i))
  refine ⟨⟨?_,?_⟩,PrimeBasis.lattice hp he hn hc.kills z⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,realVec_injective (by rw [realVec_mulVec,hx,mulVec_mulVec,
      mul_nonsing_inv _ (det_isUnit hB),one_mulVec])⟩
  rintro ⟨x,rfl⟩
  exact ⟨x,by rw [realVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit hB),one_mulVec]⟩

omit [Fintype ι] in
theorem tight_tableau (hm : ∀ f : Fin n → ι, |(A.submatrix f id).det| ≤ 3)
    (hn : ¬ IntegralPoint v) (f : Fin n → Active A b v)
    (hf : orderedDet (tightRows A b v) f ≠ 0) :
    let B := (tightRows A b v).submatrix f id
    ∃ (D : Matrix (Active A b v) (Fin n) ℤ) (H : Fin n → ℤ),
      LeastDenominator v |B.det| ∧ (|B.det| = 2 ∨ |B.det| = 3) ∧
      realMat D = realMat (tightRows A b v) * (realMat B)⁻¹ ∧ D.IsTotallyUnimodular ∧
      (∃ i, ¬ |B.det| ∣ H i) ∧ ∀ z : Fin n → ℤ,
        (IntegralPoint ((realMat B)⁻¹ *ᵥ realVec z) ↔ ∃ x, B *ᵥ x = z) ∧
        ((∃ x, B *ᵥ x = z) ↔ |B.det| ∣ H ⬝ᵥ z) := by
  let X : UnitBox (Active A b v) n := ⟨tightRows A b v,fun i ↦ -b i.val,∅⟩
  have hz (i : Active A b v) : X.slack v i = 0 := by
    change ((-b i.val : ℤ) : ℝ) + (realMat A *ᵥ v) i.val = 0
    rw [i.property,Int.cast_neg,neg_add_cancel]
  let e : Active A b v → X.Tight v := fun i ↦ ⟨i,Or.inl (hz i)⟩
  have he (i) (j) : X.tightMatrix v (e i) j = tightRows A b v i j :=
    ite_eq_left (hz i)
  have hb : X.basis v (e ∘ f) = (tightRows A b v).submatrix f id := by
    ext i j
    exact he (f i) j
  have hX : FullMinorBound (realMat X.Q) 3 :=
    UnitBox.original_bounds (X := X) fun g ↦ hm (Subtype.val ∘ g)
  obtain ⟨D,u,p,h⟩ := UnitBox.frame_of_basis (b := e ∘ f) hX hn (by rw [hb]; exact hf)
  obtain ⟨H,hH⟩ := h.congruence
  have ht := h.positions
  have hd := h.det
  rw [hb] at ht hd hH
  subst p
  refine ⟨D.submatrix e id,H,h.denominator,h.prime,?_,h.tu.submatrix _ _,?_,
    basis_integrality hH h.prime rfl⟩
  · ext i j
    change realMat D (e i) j = _
    rw [ht]
    simp only [Matrix.mul_apply,realMat,Matrix.map_apply,he]
  by_contra! hu
  exact hH.nonzero (dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hu i) (u i))

/-- Lines 27–39 of the introduction. No optimality assumption is needed.
The common denominator precedes the choice of any tight basis. -/
theorem fractionalVertex (hm : ∀ f : Fin n → ι, |(A.submatrix f id).det| ≤ 3)
    (hf : realMat A *ᵥ v ≤ realVec b)
    (hv : ∀ d, realMat A *ᵥ (v+d) ≤ realVec b → realMat A *ᵥ (v-d) ≤ realVec b → d = 0)
    (hn : ¬ IntegralPoint v) :
    let T := tightRows A b v
    Full T ∧ (∃ f, orderedDet T f ≠ 0) ∧ ∃ p : ℤ,
      LeastDenominator v p ∧ (p = 2 ∨ p = 3) ∧
      ∀ f : Fin n → Active A b v, let B := T.submatrix f id
      p ∣ B.det ∧ (B.det ≠ 0 → |B.det| = p ∧
        ∃ (D : Matrix (Active A b v) (Fin n) ℤ) (H : Fin n → ℤ),
          realMat D = realMat T * (realMat B)⁻¹ ∧ D.IsTotallyUnimodular ∧
          (∃ i, ¬ p ∣ H i) ∧ ∀ z : Fin n → ℤ,
            (IntegralPoint ((realMat B)⁻¹ *ᵥ realVec z) ↔ ∃ x, B *ᵥ x = z) ∧
            ((∃ x, B *ᵥ x = z) ↔ p ∣ H ⬝ᵥ z)) := by
  have ht := tightRows_full hf hv
  obtain ⟨g,hg⟩ := full_iff.mp ht
  obtain ⟨_,_,hp,hprime,_⟩ := tight_tableau hm hn g hg
  refine ⟨ht,⟨g,hg⟩,_,hp,hprime,fun f ↦ ?_⟩
  let B := (tightRows A b v).submatrix f id
  by_cases he : B.det = 0
  · exact ⟨he.symm ▸ dvd_zero _,fun h ↦ (h he).elim⟩
  obtain ⟨D,H,hB,_,hd,htu,hH,hz⟩ := tight_tableau hm hn f he
  have e : |B.det| = |((tightRows A b v).submatrix g id).det| :=
    le_antisymm (Int.le_of_dvd hp.1 (hB.2.2 _ hp.2.1)) (Int.le_of_dvd hB.1 (hp.2.2 _ hB.2.1))
  refine ⟨?_,fun _ ↦ ⟨e,D,H,hd,htu,?_⟩⟩
  · rw [← e]
    change |B.det| ∣ B.det
    rcases le_total 0 B.det with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_dvd]
  rw [← e]
  exact ⟨hH,hz⟩

end GroupOptimization.TrimodularIP.Introduction

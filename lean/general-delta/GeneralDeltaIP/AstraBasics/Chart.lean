import GeneralDeltaChallenges.AstraCharts
import GeneralDeltaIP.ScaledChart.Shape
import GeneralDeltaIP.CutEquivalence.Primitive
import GeneralDeltaIP.Nested.Results

/-! # Lemma 2.4. Signed replacement minors and primitive chart rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Chart

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Cap Module Saturation

variable {r n : ℕ} {I : Fin r → Fin n} {P : Mat ℚ r n}
  {L : Submodule ℚ (Vec ℚ n)}

-- Cramer's rule in the ordered coordinates, as in ScaledChart.Minors.
private theorem replacement (M : Mat ℚ r n) (I : Fin r → Fin n) (i : Fin r) (j : Fin n) :
    ((M.submatrix id I).adjugate * M) i j =
      (M.submatrix id (Function.update I i j)).det := by
  let B := M.submatrix id I
  have he : B.updateCol i (M.col j) = M.submatrix id (Function.update I i j) := by
    ext k l
    simp only [updateCol_apply, B, submatrix_apply, Function.update_apply, id_eq, col_apply]
    split <;> rfl
  change (B.adjugate *ᵥ M.col j) i = _
  rw [← cramer_eq_adjugate_mulVec, cramer_apply, he]

private theorem primitive {p q : Vec ℤ n} (h : q ⬝ᵥ p = 1) :
    Finset.univ.gcd (fun i ↦ (p i).natAbs) = 1 := by
  let d := Finset.univ.gcd (fun i ↦ (p i).natAbs)
  have e : (d : ℤ) ∣ q ⬝ᵥ p := by
    apply Finset.dvd_sum
    intro i hi
    have hd : d ∣ (p i).natAbs := Finset.gcd_dvd (f := fun j ↦ (p j).natAbs) hi
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (by simpa using hd)) _
  rw [h] at e
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast e : d ∣ 1)

private theorem chart_coordinates (h : P.submatrix id I = 1)
    (hs : Submodule.span ℚ (Set.range P.row) = L) {x : Vec ℚ n} (hx : x ∈ L) :
    (x ∘ I) ᵥ* P = x := by
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have t : P.row i ∘ I = (1 : Mat ℚ r r).row i :=
      congrArg (fun B ↦ Matrix.row B i) h
    rw [t]
    exact congrArg (fun B ↦ Matrix.row B i) (Matrix.one_mul P)
  | zero => exact zero_vecMul _
  | add x y _ _ hx hy =>
    change (x ∘ I + y ∘ I) ᵥ* P = _
    rw [add_vecMul, hx, hy]
  | smul c x _ hx =>
    change (c • (x ∘ I)) ᵥ* P = _
    rw [smul_vecMul, hx]

private theorem elementary (h : P.submatrix id I = 1)
    (hs : Submodule.span ℚ (Set.range P.row) = L) (i : Fin r)
    (y : Vec ℚ n) (hn : y ≠ 0) (hy : y ∈ L)
    (sub : Function.support y ⊆ Function.support (P.row i)) :
    Function.support y = Function.support (P.row i) := by
  have eq : y = y (I i) • P.row i := by
    refine (chart_coordinates h hs hy).symm.trans ?_
    ext j
    rw [vecMul, dotProduct, Finset.sum_eq_single i]
    · rfl
    · intro k _ hki
      have zero : P.row i (I k) = 0 := by
        change P.submatrix id I i k = 0
        rw [h, Matrix.one_apply_ne hki.symm]
      have e : y (I k) = 0 := by
        by_contra h'
        exact (sub (show I k ∈ Function.support y from h')) zero
      simp [e]
    simp
  have pos : y (I i) ≠ 0 := by
    intro e
    apply hn
    exact eq.trans (by rw [e, zero_smul])
  refine Set.Subset.antisymm sub (fun j hj ↦ ?_)
  rw [Function.mem_support, eq, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero pos hj

private theorem direction (h : P.submatrix id I = 1)
    (hs : Submodule.span ℚ (Set.range P.row) = L) (i : Fin r)
    (a : ℚ) (ha : a ≠ 0) (z : Vec ℤ n) (hz : a • P.row i = intVec ℚ z) :
    ∃ (c : Vec ℤ n) (t : ℚ), CircuitIn (intVec ℚ) L c ∧ t ≠ 0 ∧ P.row i = t • intVec ℚ c := by
  have ne : z ≠ 0 := by
    have hi : P.row i (I i) = 1 := congrArg (fun B ↦ Matrix.row B i i) h |>.trans
      (Matrix.one_apply_eq _)
    intro e
    have := congrFun hz (I i)
    simp [e,intVec,ha] at this
    exact one_ne_zero (hi.symm.trans this)
  obtain ⟨c,q,d,hd,hq,he⟩ := Gain.primitive_gain z ne
  have cd : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  let t := a⁻¹ * d
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero ha) cd
  have eq : P.row i = t • intVec ℚ c := by
    rw [← inv_smul_smul₀ ha (P.row i), hz, he]
    ext j
    simp [t,intVec,mul_assoc]
  refine ⟨c, t, ⟨?_, ?_, primitive hq, ?_⟩, ht, eq⟩
  · intro h0
    rw [h0, dotProduct_zero] at hq
    exact zero_ne_one hq
  · have hx : P.row i ∈ L := hs ▸ Submodule.subset_span (Set.mem_range_self _)
    rw [eq] at hx
    change intVec ℚ c ∈ L
    simpa only [inv_smul_smul₀ ht] using L.smul_mem t⁻¹ hx
  have supp : Function.support c = Function.support (P.row i) := by
    ext j
    simp [Function.mem_support,eq,intVec,ht]
  rw [supp]
  exact elementary h hs i

theorem chartLaw : ChartLaw := by
  intro r n L b I A π P hn
  let M := overQ A
  let U := M.submatrix id I
  have cast (J : Fin r → Fin n) : (π J : ℚ) = (M.submatrix id J).det := Int.cast_det _
  have hd : (π I : ℚ) ≠ 0 := by exact_mod_cast hn
  have hu : U.det ≠ 0 := by rw [cast] at hd; exact hd
  have pivot : P.submatrix id I = 1 := nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu)
  have sp : Submodule.span ℚ (Set.range P.row) = L := by
    have e := Gain.chart_span M U hu (one_ne_zero : (1 : ℚ) ≠ 0)
    rw [one_smul] at e
    exact e.trans (Intersection.presents_rows b).2
  let z := fun i j ↦ π (Function.update I i j)
  have ratio (i j) : P i j = (z i j : ℚ) / π I := by
    change (U⁻¹ * M) i j = _
    rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      replacement M I, div_eq_inv_mul]
    rw [show (z i j : ℚ) = _ from cast _, cast I]
  have mul (i j) : (π I : ℚ) * P i j = (z i j : ℚ) := by
    rw [ratio, mul_div_cancel₀ _ hd]
  refine ⟨pivot, fun i j ↦ ⟨ratio i j, z i j, mul i j, Intersection.maximal_bound b _⟩, ?_⟩
  exact fun i ↦ direction pivot sp i (π I) hd (z i) (funext (mul i))

end GroupOptimization.GeneralDeltaIP.Astra.Chart

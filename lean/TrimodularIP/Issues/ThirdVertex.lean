import TrimodularIP.Algorithm.ShiftVertex
import TrimodularIP.Algorithm.Odd
import TrimodularIP.Reduction.Rank

/-!
# Several loose rows can become tight in Case 1 of Lemma 3.5

Maximize −x with threshold −2 on the interval [1/2, 2/3].
The two copies of 3x − 1 reach one together. The proof of the
threshold test only uses the existence of a newly tight row.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.ThirdVertex

open Matrix Circuits Polyhedra IP UnitBox
open scoped Classical

def X : UnitBox (Fin 3) 1 := ⟨!![2; 3; 3], fun _ ↦ -1, ∅⟩
def v : Fin 1 → ℝ := fun _ ↦ 1/2
def ℓ : Fin 1 → ℤ := fun _ ↦ -1
def r : Fin 1 → ℤ := fun _ ↦ 1

theorem full : Full X.Q := by
  apply linearIndependent_unique_iff.mpr
  intro hz
  have he := congrFun hz 0
  norm_num [X, realMat, col] at he

theorem minors (f : Fin 1 → Fin 3) : |(X.Q.submatrix f id).det| ≤ 3 := by
  simp only [det_fin_one, submatrix_apply, id_eq]
  generalize f 0 = i
  fin_cases i <;> norm_num [X]

theorem values (x : Fin 1 → ℝ) :
    X.slack x = ![2 * x 0 - 1, 3 * x 0 - 1, 3 * x 0 - 1] := by
  ext i
  fin_cases i <;> norm_num [slack, X, realMat, mulVec, dotProduct] <;> ring

theorem initial : X.slack v = ![0, 1/2, 1/2] := by
  rw [values]
  norm_num [v]

theorem lower {x : Fin 1 → ℝ} (hx : X.Feasible x) : 1/2 ≤ x 0 := by
  have h := (hx.1 0).1
  rw [values] at h
  norm_num at h
  linarith

theorem vertex : X.Vertex v := by
  refine ⟨⟨fun i ↦ ?_, by simp [X]⟩, fun d hp hn ↦ ?_⟩
  · rw [initial]
    fin_cases i <;> norm_num
  · have a := lower hp
    have b := lower hn
    ext i
    fin_cases i
    simp [v] at a b ⊢
    linarith

theorem optimal (x : Fin 1 → ℝ) (hx : X.Feasible x) :
    realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v := by
  simpa [ℓ, v, dotProduct] using lower hx

def first : X.Tight v := ⟨0, .inl (by rw [initial]; rfl)⟩
def B := X.basis v (fun _ : Fin 1 ↦ first)

theorem basis_value : B = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  change (if X.slack v 0 = 0 then X.Q 0 0 else -X.Q 0 0) = 2
  rw [initial, ite_eq_left (by rfl)]
  rfl

theorem only (i : X.Tight v) : i = first := by
  rcases i with ⟨i,h⟩
  rw [initial] at h
  apply Subtype.ext
  fin_cases i
  · rfl
  · norm_num at h
  · norm_num at h

theorem loose (i : Fin 3) (hi : i ≠ 0) : 0 < X.slack v i ∧ X.slack v i < 1 := by
  rw [initial]
  fin_cases i
  · exact (hi rfl).elim
  · norm_num
  · norm_num

theorem chart : ∃ D w, X.Coordinates v B D w 2 := by
  have hn := not_integral_of_loose (X := X) (v := v) ⟨1, loose 1 (by decide)⟩
  have hd : |B.det| = 2 := by rw [basis_value]; norm_num [det_fin_one]
  obtain ⟨D,w,p,h⟩ := (coordinatesAtFractionalVertex X v minors vertex hn).2
    (fun _ ↦ first) (abs_pos.mp (hd.trans_gt (by decide)))
  have hp : p = 2 := h.det.symm.trans hd
  exact ⟨D,w,hp ▸ h⟩

variable {D : Matrix (X.Tight v) (Fin 1) ℤ} {w H : Fin 1 → ℤ}

theorem points (h : X.Coordinates v B D w 2) :
    pointAt B v (realVec r) = realVec r ∧ thirdShift B v r = fun _ ↦ 2/3 := by
  have ha : coordinatesOf B v (realVec r) = realVec r := by
    ext i
    fin_cases i
    norm_num [coordinatesOf, basis_value, realMat, mulVec, dotProduct, v, r]
  have hb : coordinatesOf B v (fun _ ↦ 2/3) = (1/3 : ℝ) • realVec r := by
    ext i
    fin_cases i
    norm_num [coordinatesOf, basis_value, realMat, mulVec, dotProduct, v, r]
  exact ⟨by simpa only [ha] using h.at_coordinates (realVec r),
    by simpa only [hb, thirdShift] using h.at_coordinates (fun _ ↦ 2/3)⟩

theorem reading (h : X.Coordinates v B D w 2) (y : Fin 1 → ℤ) (i : X.Tight v) :
    (D *ᵥ y) i = y 0 := by
  obtain ⟨j,hj⟩ := h.identity.integral 0
  rw [only i, ← only j]
  exact hj y

theorem selected (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H)
    (b : X.Tight v → ℝ) : (X.vertexLabel v D w H 2).Answer b (some r) := by
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩, fun y hy ↦ ?_⟩
  · change 0 ≤ (D *ᵥ r) i
    rw [reading h]
    decide
  · change (D *ᵥ r) i ≤ 1
    rw [reading h]
    decide
  · intro i hi
    exact (show False from hi).elim
  · exact (ht.test r).mp ⟨r, (points h).1.symm⟩
  · have hl : 0 ≤ (D *ᵥ y) first := hy.lower first
    have hu : (D *ᵥ y) first ≤ 1 := hy.upper first
    rw [reading h] at hl hu
    have hn : y 0 ≠ 0 := by
      intro hz
      apply (odd_mod ht).mp hy.residue
      simp [dotProduct, hz]
    have he : y = r := by
      ext j
      fin_cases j
      change y 0 = 1
      omega
    subst y
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩

theorem loss (h : X.Coordinates v B D w 2) {b : X.Tight v → ℝ}
    (hb : X.OptimalPrices v ℓ b) : b ⬝ᵥ realVec (D *ᵥ r) = 1/2 := by
  have he := hb.coordinates h (x := pointAt B v (realVec r)) (by simp [FixedOK, X])
  rw [h.coordinates_at, ← realVec_mulVec, (points h).1] at he
  norm_num [dotProduct, ℓ, v, r] at he ⊢
  exact he

/-- A minimum-loss, fewest-ones odd ray in the shift branch. Both distinct
loose indices violate the upper bound at the full step and hit one at the
third step. The initial tight row then reads one third. -/
theorem counterexample :
    (overQ X.Q).rank = 1 ∧ RankMinors X.Q 3 ∧ X.Vertex v ∧ ¬ IntegralPoint v ∧
    (∀ x, X.Feasible x → realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v) ∧
    (∃ f, B = X.basis v f) ∧
    ∃ D w H b, X.Coordinates v B D w 2 ∧ ChartTest B v w 2 H ∧
      X.OptimalPrices v ℓ b ∧ (X.vertexLabel v D w H 2).Answer b (some r) ∧
      PositionRay D r ∧
      let δ := b ⬝ᵥ realVec (D *ᵥ r)
      δ = 1/2 ∧ gap ℓ (-2) v = 3/2 ∧ 2 * δ < gap ℓ (-2) v ∧
      ¬ X.Feasible (pointAt B v (realVec r)) ∧
      X.Vertex (thirdShift B v r) ∧ LeastDenominator (thirdShift B v r) 3 ∧
      X.slack (thirdShift B v r) 0 = 1/3 ∧
      ∃ i j : X.Loose v, i ≠ j ∧ ∀ k ∈ ({i,j} : Set (X.Loose v)),
        X.slack v k.val = 1/2 ∧ X.slack (pointAt B v (realVec r)) k.val = 2 ∧
        X.slack (thirdShift B v r) k.val = 1 := by
  obtain ⟨D,w,h⟩ := chart
  obtain ⟨H,ht⟩ := h.congruence
  obtain ⟨b,hb⟩ := optimalPrices_exist vertex.1 optimal
  have hy := selected h ht b
  have hr := odd_minimum_ray h ht hb.lower hy
  have hg : gap ℓ (-2) v = 3/2 := by norm_num [gap, dotProduct, ℓ, v]
  have hf : ¬X.Feasible (pointAt B v (realVec r)) := by
    intro hp
    have hu := (hp.1 1).2
    rw [(points h).1, values] at hu
    norm_num [r] at hu
  let i : X.Loose v := ⟨1, loose 1 (by decide)⟩
  let j : X.Loose v := ⟨2, loose 2 (by decide)⟩
  have hv := h.third_vertex ht vertex.1 hr hy.1 hf
  obtain ⟨a,_⟩ := h.shift_thirds hr
  obtain ⟨⟨f,hf'⟩,hc⟩ := coordinatesAtFractionalVertex X _ minors hv (not_integral_of_loose a)
  obtain ⟨_,_,p,hp⟩ := hc f hf'
  have hd := hp.denom
  rw [h.shift_denominator hr hp] at hd
  refine ⟨Short.rank_of_full full, Short.rank_minors full minors, vertex,
    not_integral_of_loose i, optimal, ⟨fun _ ↦ first, rfl⟩,
    D,w,H,b,h,ht,hb,hy,hr,loss h hb,hg,?_,hf,
    hv,hd,?_,i,j,?_,?_⟩
  · rw [loss h hb, hg]
    norm_num
  · rw [(points h).2, values]
    norm_num
  · intro e
    have he : (1 : Fin 3) = 2 := congrArg Subtype.val e
    exact (by decide : (1 : Fin 3) ≠ 2) he
  · intro k hk
    refine ⟨h.loose_half k, ?_⟩
    rw [(points h).1, (points h).2, values (realVec r), values (fun _ ↦ 2/3)]
    have he : k = i ∨ k = j := hk
    rcases he with e | e
    · rw [e]
      norm_num [i, r]
    · rw [e]
      norm_num [j, r]

end GroupOptimization.TrimodularIP.Issues.ThirdVertex

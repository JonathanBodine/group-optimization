import TrimodularIP.Algorithm.Selected

/-!
# Lemma 3.3(b) · Cost, distance to a bit, and congruence representatives

A representative on the lattice in position space is tested on integer
images Dy. Weighted minimization keeps the same form and selects an
independent support. The original distance of a selected constraint is
bounded by its oriented displacement.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Representatives Sites Function Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n K : ℕ} {X : UnitBox ι n} {v u : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {p : ℤ} {w H : Fin n → ℤ} {a : X.Tight v → ℤ}

def coordinatesOf (B : Matrix (Fin n) (Fin n) ℤ) (v u : Fin n → ℝ) := realMat B *ᵥ (u - v)

theorem Coordinates.inward (h : X.Coordinates v B D w p) (u : Fin n → ℝ) :
    realMat D *ᵥ coordinatesOf B v u = realMat (X.tightMatrix v) *ᵥ (u - v) := by
  have hn : B.det ≠ 0 := abs_pos.mp (h.det.trans_gt h.denom.1)
  rw [coordinatesOf,h.positions,mulVec_mulVec,nonsing_inv_mul_cancel_right _ _ (det_isUnit hn)]

theorem Coordinates.position (h : X.Coordinates v B D w p) (u : Fin n → ℝ)
    (i : X.Tight v) : (realMat D *ᵥ coordinatesOf B v u) i =
      if X.slack v i.val = 0 then X.slack u i.val else 1 - X.slack u i.val := by
  rw [h.inward]
  change realMat (X.tightMatrix v) i ⬝ᵥ (u - v) = _
  rw [X.tight_sign]
  rcases i.property with hi|hi
  · rw [ite_eq_left hi,ite_eq_left hi,dotProduct_sub]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 0 at hi
    change _ = (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ u
    linarith
  · have hz : X.slack v i.val ≠ 0 := by rw [hi]; norm_num
    rw [ite_eq_right hz,ite_eq_right hz,neg_dotProduct,dotProduct_sub]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 1 at hi
    change _ = 1 - ((X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ u)
    linarith

theorem Coordinates.bounds (h : X.Coordinates v B D w p) (hu : X.Feasible u) :
    0 ≤ realMat D *ᵥ coordinatesOf B v u ∧ realMat D *ᵥ coordinatesOf B v u ≤ 1 := by
  constructor <;> intro i <;> rw [h.position] <;> split <;>
    simp only [Pi.zero_apply,Pi.one_apply] <;> linarith [hu.1 i.val]

theorem distance_le_cost (h : X.Coordinates v B D w p) (hu : X.Feasible u)
    (a : X.Tight v → ℤ) :
    (∑ i ∈ selected a, min (X.slack u i) (1 - X.slack u i)) ≤
      cost (realVec a) (realMat D *ᵥ coordinatesOf B v u) := by
  unfold selected cost
  rw [sum_image Subtype.val_injective.injOn]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ ↦ mul_nonneg (abs_nonneg _) ((h.bounds hu).1 i)))
  intro i hi
  have hp : 1 ≤ |a i| := Int.add_one_le_of_lt (abs_pos.mpr (mem_filter.mp hi).2)
  have hp' : 1 ≤ |realVec a i| := by rw [realVec_apply]; exact_mod_cast hp
  refine le_trans ?_ (le_mul_of_one_le_left ((h.bounds hu).1 i) hp')
  rw [h.position]
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem CloseRows.of_independent (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    (hu : X.Feasible u) (hs : IndependentPositions (columns D) (support a))
    (ha : ∀ y : Fin n → ℤ, a ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p])
    (hb : cost (realVec a) (realMat D *ᵥ coordinatesOf B v u) ≤ (K : ℝ)) :
    X.CloseRows u K (selected a) p (liftCoeff a) :=
  ⟨h.prime,selected_independent h hs,selected_dependence h ht ha,(distance_le_cost h hu a).trans hb⟩

theorem select_support (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    (hu : X.Feasible u) (ha : ∀ y : Fin n → ℤ, a ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p])
    (hb : cost (realVec a) (realMat D *ᵥ coordinatesOf B v u) ≤ (K : ℝ)) :
    ∃ b : X.Tight v → ℤ, X.CloseRows u K (selected b) p (liftCoeff b) := by
  obtain ⟨_,b,_,_,_,he,hs,_,_,hmin⟩ :=
    integralBoxDuality (UnitSpace.of_columns h.tu) (integral_row _ a) (h.bounds hu).1
  refine ⟨b,CloseRows.of_independent h ht hu hs ?_ ((hmin _ (fun _ _ ↦ rfl)).trans hb)⟩
  intro y
  have hm : realVec (D *ᵥ y) ∈ columns D := by rw [realVec_mulVec]; exact ⟨_,rfl⟩
  have eq := he _ hm
  rw [realVec_dot,realVec_dot] at eq
  rw [Int.cast_injective (α := ℝ) eq]
  exact ha y

/-- Lemma 3.3(b), mathematical row selection. The functional h on
positions is specified by its values on integer images. Placing H on
the identity rows and zeros elsewhere is one such h. -/
theorem rows_from_representative (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    (hu : X.Feasible u) (g : X.Tight v → ℤ)
    (hg : ∀ y, g ⬝ᵥ (D *ᵥ y) = H ⬝ᵥ y)
    (ha : ∀ q, realVec q ∈ columns D → a ⬝ᵥ q ≡ g ⬝ᵥ q [ZMOD p])
    (hb : cost (realVec a) (realMat D *ᵥ coordinatesOf B v u) ≤ (K : ℝ)) :
    ∃ J μ, X.CloseRows u K J p μ := by
  have hcong (y) : a ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p] := by
    rw [← hg y]
    exact ha _ (by rw [realVec_mulVec]; exact ⟨_,rfl⟩)
  obtain ⟨b,hb'⟩ := select_support h ht hu hcong hb
  exact ⟨_,_,hb'⟩

end GroupOptimization.TrimodularIP.UnitBox

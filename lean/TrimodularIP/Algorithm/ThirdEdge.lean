import TrimodularIP.Algorithm.ShiftVertex

/-!
# The edge traversed in the denominator-two case of Lemma 3.5

Rows that meet a new bound at the one-third step need not be unique.
The old bounds retained at both endpoints cut out exactly the intervening
segment, even with fixed rows or repeated constraints.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v d : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H r : Fin n → ℤ}

/-- Classify each originally loose row by its full slope and its slack
at the one-third step, including every row that reaches a bound. -/
theorem Coordinates.third_landing (h : X.Coordinates v B D w 2)
    (ht : ChartTest B v w 2 H) (hr : PositionRay D r)
    (hy : (X.vertexLabel v D w H 2).Feasible r) (i : X.Loose v) :
    let s := (realMat X.Q *ᵥ stepVector B r) i.val
    let y := X.slack (thirdShift B v r) i.val
    (s = -3/2 ∧ y = 0) ∨ (s = -1/2 ∧ y = 1/3) ∨
    (s = 1/2 ∧ y = 2/3) ∨ (s = 3/2 ∧ y = 1) := by
  obtain ⟨x,hx⟩ : IntegralPoint (pointAt B v (realVec r)) := (ht.test r).mpr hy.residue
  obtain ⟨k,hk⟩ := slack_multiple (X := X) (a := 1)
    (v := pointAt B v (realVec r)) ⟨x,by simpa using hx⟩ i.val
  rw [Int.cast_one,one_mul,point_slack,h.loose_half i] at hk
  have ha := abs_le.mp (h.loose_change hr i)
  have hl : -1 ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith)
  have hu : k ≤ 2 := by exact_mod_cast (show (k:ℝ) ≤ 2 by linarith)
  dsimp only
  rw [shift_slack,h.loose_half i]
  have cases : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at hk
  · left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; left; constructor <;> linarith
  · right; right; right; constructor <;> linarith

/-- The homogeneous equations of the retained bounds force a direction
into the line of the ray, without requiring any feasible perturbation. -/
theorem Coordinates.retained_line (h : X.Coordinates v B D w 2)
    (hr : PositionRay D r)
    (hd : ∀ i : X.Tight v, X.slack (thirdShift B v r) i.val = X.slack v i.val →
      (realMat X.Q *ᵥ d) i.val = 0) :
    ∃ a : ℝ, d = a • stepVector B r := by
  have sub : support (realMat D *ᵥ (realMat B *ᵥ d)) ⊆ support (realVec (D *ᵥ r)) := by
    intro i hi
    by_contra hz
    have h0 : (D *ᵥ r) i = 0 := by
      have : realVec (D *ᵥ r) i = 0 := notMem_support.mp hz
      simpa using this
    have hq := hd i (h.unchanged i h0)
    apply hi
    rw [h.positions,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (det_isUnit h.det_ne),Matrix.mul_one]
    change realMat (X.tightMatrix v) i ⬝ᵥ d = _
    rw [tight_sign]
    split
    · exact hq
    · rw [neg_dotProduct]
      exact neg_eq_zero.mpr hq
  obtain ⟨a,ha⟩ := hr.1.elementary.line
    (y := realMat D *ᵥ (realMat B *ᵥ d)) ⟨_,rfl⟩ sub
  rw [realVec_mulVec,← mulVec_smul] at ha
  have hb := (h.identity.empty h.tu).injective ha
  refine ⟨a,?_⟩
  have he := congrArg ((realMat B)⁻¹).mulVec hb
  rw [mulVec_mulVec,nonsing_inv_mul _ (det_isUnit h.det_ne),one_mulVec,mulVec_smul] at he
  exact he

/-- A changed tight row both distinguishes the endpoints and forbids
continuation of the edge backwards. -/
theorem Coordinates.third_start (h : X.Coordinates v B D w 2)
    (hr : PositionRay D r) :
    v ≠ thirdShift B v r ∧ ∀ t : ℝ, X.Feasible (v + t • stepVector B r) → 0 ≤ t := by
  obtain ⟨i,hne⟩ := exists_coord hr.1.elementary.ne
  have h1 : (D *ᵥ r) i = 1 := (hr.binary h.tu i).resolve_left (by simpa using hne)
  have e := h.shift_value r i
  rw [h1,Int.cast_one,mul_one] at e
  constructor
  · intro he
    have he' := congrArg (fun y ↦ X.slack y i.val) he
    change X.slack v i.val = X.slack (thirdShift B v r) i.val at he'
    rcases i.property with hz|hz <;> rw [← he',hz] at e <;> norm_num at e
  intro t ht
  have ha := ht.1 i.val
  rw [slack_step] at ha
  rw [shift_slack] at e
  rcases i.property with hz|hz
  · rw [hz,ite_eq_left rfl] at e
    have hs : (realMat X.Q *ᵥ stepVector B r) i.val = 1 := by linarith
    rw [hs,mul_one,hz] at ha
    linarith
  · rw [hz,ite_eq_right one_ne_zero] at e
    have hs : (realMat X.Q *ᵥ stepVector B r) i.val = -1 := by linarith
    rw [hs,mul_neg_one,hz] at ha
    linarith

/-- The face obtained by imposing all common tight bounds is precisely
the closed segment between the starting point and the new vertex. -/
theorem Coordinates.third_edge (h : X.Coordinates v B D w 2)
    (ht : ChartTest B v w 2 H) (hv : X.Feasible v)
    (hr : PositionRay D r) (hy : (X.vertexLabel v D w H 2).Feasible r)
    (hf : ¬X.Feasible (pointAt B v (realVec r))) (x : Fin n → ℝ) :
    (X.Feasible x ∧ ∀ i : X.Tight v, X.slack (thirdShift B v r) i.val = X.slack v i.val →
      X.slack x i.val = X.slack v i.val) ↔
    ∃ t ∈ Set.Icc (0:ℝ) (1/3), x = v + t • stepVector B r := by
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨t,htx⟩ := h.retained_line (d := x-v) hr (by
      intro i hi
      have hz := he i hi
      unfold slack at hz
      rw [mulVec_sub,Pi.sub_apply]
      linarith)
    have ex : x = v + t • stepVector B r := by rw [← htx]; abel
    rw [ex] at hx
    refine ⟨t,⟨(h.third_start hr).2 t hx,?_⟩,ex⟩
    obtain ⟨i,hi,_⟩ := h.new_tight ht hv hr hy hf
    have ha := hx.1 i.val
    rw [slack_step,h.loose_half i] at ha
    rcases h.third_landing ht hr hy i with ⟨hs,_⟩|⟨_,hs⟩|⟨_,hs⟩|⟨hs,_⟩
    · rw [hs] at ha; linarith
    · rcases hi with hi|hi <;> linarith
    · rcases hi with hi|hi <;> linarith
    · rw [hs] at ha; linarith
  rintro ⟨t,⟨hl,hu⟩,rfl⟩
  have hw := h.third_feasible hv hr hy
  have same (i : ι) (hi : X.slack (thirdShift B v r) i = X.slack v i) :
      X.slack (v + t • stepVector B r) i = X.slack v i := by
    rw [shift_slack] at hi
    have hz : (realMat X.Q *ᵥ stepVector B r) i = 0 := by linarith
    rw [slack_step,hz,mul_zero,add_zero]
  refine ⟨⟨?_,?_⟩,fun i ↦ same i.val⟩
  · intro i
    have hv' := hv.1 i
    have hw' := hw.1 i
    rw [shift_slack] at hw'
    rw [slack_step]
    rcases le_total 0 ((realMat X.Q *ᵥ stepVector B r) i) with hs|hs
    · constructor <;> linarith [mul_nonneg hl hs,mul_le_mul_of_nonneg_right hu hs]
    · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hl hs,
        mul_le_mul_of_nonpos_right hu hs]
  · intro i hi
    exact (same i ((hw.2 i hi).trans (hv.2 i hi).symm)).trans (hv.2 i hi)

end GroupOptimization.TrimodularIP.UnitBox

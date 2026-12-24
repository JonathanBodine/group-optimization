import TrimodularIP.Algorithm.Vertex
import TrimodularIP.Structure.CircuitRow

/-!
# Coordinates at a fractional vertex, Lemma 3.2(a)

All bounds here are for the original full-order determinant promise.
The free choice of the row basis is important when changing vertices.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
    {b : Fin n → X.Tight v} {p : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {u : Fin n → ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}

/-- Collect the conclusions already available before examining any loose row. -/
structure Frame (X : UnitBox ι n) (v : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (X.Tight v) (Fin n) ℤ) (u : Fin n → ℤ) (p : ℤ) : Prop where
  original : FullMinorBound (realMat X.Q) 3
  basisRows : SignedRows (realMat X.Q) (realMat B)
  origin : realMat B *ᵥ v = realVec u
  denominator : LeastDenominator v p
  prime : p = 2 ∨ p = 3
  det : |B.det| = p
  positions : realMat D = realMat (X.tightMatrix v) * (realMat B)⁻¹
  tu : D.IsTotallyUnimodular
  identity : HasIdentityRows D
  congruence : ∃ H, ChartTest B v u p H

theorem Frame.nonsing (h : Frame X v B D u p) : B.det ≠ 0 :=
  abs_pos.mp (h.det.trans_gt h.denominator.1)

theorem Frame.minors (h : Frame X v B D u p) :
    SquareMinorBound (realMat X.Q * (realMat B)⁻¹) (3 / (p : ℝ)) := by
  have he : |(B.det : ℝ)| = p := by exact_mod_cast h.det
  rw [← he]
  exact inverse_minor_bound h.original h.basisRows h.nonsing

/-- Stack the position rows with any family of signed transformed rows. -/
theorem Frame.mixed {κ : Type} (h : Frame X v B D u p) {R : Matrix κ (Fin n) ℝ}
    (hr : SignedRows (realMat X.Q) R) :
    SquareMinorBound (stacked D (R * (realMat B)⁻¹)) (3 / (p : ℝ)) := by
  unfold stacked
  rw [h.positions]
  exact h.minors.select (((X.tight_selection v).mul _).fromRows (hr.mul _))

theorem frame_tu (hp : p = 2 ∨ p = 3)
    (hm : SquareMinorBound (realMat D) (3 / (p : ℝ))) : D.IsTotallyUnimodular := by
  intro k I J _ _
  have hb : 3 / (p : ℝ) < 2 := by rcases hp with rfl|rfl <;> norm_num
  have he : (((D.submatrix I J).det : ℤ) : ℝ) = ((realMat D).submatrix I J).det :=
    Int.cast_det _
  have hh := (hm k I J).trans_lt hb
  rw [← he] at hh
  have ht : |(D.submatrix I J).det| < 2 := by exact_mod_cast hh
  exact (Polyhedra.sign_iff_abs_le _).mpr (Int.le_of_lt_add_one ht)

theorem frame_identity (hb : (X.basis v b).det ≠ 0)
    (hd : realMat D = realMat (X.tightMatrix v) * (realMat (X.basis v b))⁻¹) :
    HasIdentityRows D := by
  intro j
  refine ⟨b j,fun y ↦ ?_⟩
  rw [hd]
  change ((realMat (X.basis v b) * (realMat (X.basis v b))⁻¹) *ᵥ y) j = _
  rw [mul_nonsing_inv _ (det_isUnit hb),one_mulVec]

theorem original_bounds (h : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3) :
    FullMinorBound (realMat X.Q) 3 := by
  intro f
  rw [← cast_orderedDet]
  have hb : |orderedDet X.Q f| ≤ 3 := h f
  exact_mod_cast hb

/-- The data of §3.2(a) and the first assertion of (b), for every basis. -/
theorem frame_of_basis (h : FullMinorBound (realMat X.Q) 3) (hv : ¬IntegralPoint v)
    (hb : (X.basis v b).det ≠ 0) :
    ∃ D u p, Frame X v (X.basis v b) D u p := by
  let B := X.basis v b
  have hs : SignedRows (realMat X.Q) (realMat B) := (X.tight_selection v).trans
    (fun i ↦ ⟨b i,1,abs_one,fun j ↦ (one_mul _).symm⟩)
  have hm : |B.det| ≤ 3 := by
    have he : |(realMat B).det| ≤ 3 := h.select hs id
    rw [realMat_det] at he
    exact_mod_cast he
  choose z hz using X.tight_integer v
  let u := z ∘ b
  have hu : realMat B *ᵥ v = realVec u := by ext i; exact hz (b i)
  let p := |B.det|
  obtain ⟨hp,hp',ht⟩ := chart_denominator (B := B) (p := p) hb hm rfl hv hu
  choose r hr using fun i ↦ tight_row_integral hp' (B := B) rfl hv hu
    ((X.tightMatrix v) i) (z i) (hz i)
  let D := of r
  have hd : realMat D = realMat (X.tightMatrix v) * (realMat B)⁻¹ := by
    ext i j
    exact congrFun (hr i) j
  refine ⟨D,u,p,h,hs,hu,hp,hp',rfl,hd,frame_tu hp' ?_,frame_identity hb hd,ht⟩
  have he : |(B.det : ℝ)| = p := by exact_mod_cast (rfl : |B.det| = p)
  rw [hd,← he]
  exact (inverse_minor_bound h hs hb).select ((X.tight_selection v).mul _)

end GroupOptimization.TrimodularIP.UnitBox

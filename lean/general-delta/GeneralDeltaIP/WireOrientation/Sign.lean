import GeneralDeltaIP.WireOrientation.Links
import GeneralDeltaIP.PotentialStep.Basis
import GeneralDeltaIP.PinLift.Bounds
import GeneralDeltaIP.ClassReduction.Frame
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.WordVertex.Results

/-! # Reversing a selected set of measurements

Column signs act on real coordinates by an involution. On the potential
part the same involution is realized by swapping the endpoints of each
negative measurement. On the regular core, sign a full TU presentation.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Cap

namespace Wiring.Orientation

variable {V : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {B : Finset (Fin N)} {D : Wiring V N} {s : Fin N → ℤ}

private def twist (s : Fin N → ℤ) : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun x i := x i * s i
  map_add' x y := by ext; simp [add_mul]
  map_smul' t x := by ext; simp [mul_assoc]

private theorem span_sign (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) :
    rowSpace (signedCols T s) = (rowSpace T).map (twist s) := by
  rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
  funext i j
  exact Int.cast_mul _ _

private theorem regular (fit : Fits TUFamily T) (hs : ∀ i, |s i| = 1) :
    Fits TUFamily (signedCols T s) := by
  obtain ⟨k, U, _, pres, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fit)
  rw [Fits, span_sign, ← pres.2, ← span_sign]
  exact ((MaxMinors.of_tu tu pres.1).reorient hs).cap

def orient (D : Wiring V N) (s : Fin N → ℤ) : Wiring V N :=
  { D with
    src := fun i ↦ if s i = 1 then D.src i else D.dst i
    dst := fun i ↦ if s i = 1 then D.dst i else D.src i }

theorem links (D : Wiring V N) (s : Fin N → ℤ) (x y : V) :
    (∃ i, D.Link i x y) ↔ ∃ i, (orient D s).Link i x y := by
  apply exists_congr
  intro i
  by_cases eq : s i = 1
  · simp [Link, Goes, orient, eq]
  simp only [Link, Goes, orient, ite_eq_right eq]
  tauto

private theorem invol (hs : ∀ i, |s i| = 1) (x : Fin N → ℝ) :
    realGain s * (realGain s * x) = x := by
  funext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with eq | eq <;> simp [realGain, eq]

private theorem flip_read (D : Wiring V N) (hs : ∀ i, |s i| = 1) (p : V → ℝ) :
    (orient D s).read p = realGain s * D.read p := by
  funext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with eq | eq <;>
    norm_num [read, orient, realGain, eq]

private theorem mul (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) (x : Fin N → ℝ) :
    realMatrix (signedCols T s) *ᵥ x = realMatrix T *ᵥ (realGain s * x) := by
  ext i
  simp [realMatrix, signedCols, realGain, mulVec, dotProduct, mul_assoc]

theorem represents (rep : D.Represents T B) (hs : ∀ i, |s i| = 1) :
    (orient D s).Represents (signedCols T s) B := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · intro i hi
    simp [orient, (rep.1 i hi).1, (rep.1 i hi).2]
  · exact regular (s := s ∘ B.orderEmbOfFin rfl) rep.2.1 (fun i ↦ hs _)
  rw [mul, rep.2.2]
  constructor
  · rintro ⟨u, p, supp, ker, odd, eq⟩
    refine ⟨realGain s * u, p, fun i hi ↦ by simp [supp i hi], ?_, odd, ?_⟩
    · rw [mul, invol hs, ker]
    rw [flip_read D hs, ← mul_add, ← eq, invol hs]
  rintro ⟨u, p, supp, ker, odd, eq⟩
  rw [mul] at ker
  refine ⟨realGain s * u, p, fun i hi ↦ by simp [supp i hi], ker, odd, ?_⟩
  rw [eq, flip_read D hs, mul_add, invol hs]

end Wiring.Orientation

theorem potentialSign : PotentialSign := by
  intro q A N h T fit s hs
  obtain ⟨V, finite, D, B, rep, ground, pack⟩ := wired_of_fit fit
  obtain ⟨graph, gr⟩ := Wiring.same_links (D := D) (E := Wiring.Orientation.orient D s)
    (A := A) rfl (Wiring.Orientation.links D s)
  exact Wired.fit ⟨V, finite, _, B, Wiring.Orientation.represents rep hs,
    gr ground, graph ▸ pack⟩

end GroupOptimization.GeneralDeltaIP.Gain

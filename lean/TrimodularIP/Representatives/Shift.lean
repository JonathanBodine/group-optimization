import TrimodularIP.Representatives.SquareValues
import TrimodularIP.Representatives.Splitting

/-!
# Integer lifts in the four-dimensional extension of the square

Appendix B.2, Step 2. A shift is the signed value of one ordinary
coordinate at a fixed integral lift q. Three independent rows with
vanishing shifted values certify that a new lift is a base circuit.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b : κ} {R : Triple →ₗ[ℝ] (ι → ℝ)}
  {q h : ι → ℤ} {i : ι} {f g k : Triple → ℝ} {d e l : ℤ}

def ShiftAt (R : Triple →ₗ[ℝ] (ι → ℝ)) (q : ι → ℤ) (i : ι) (f : Triple → ℝ) (d : ℤ) :
    Prop :=
  SignedCopy R i f ∧ ∀ x y z : ℤ, f ![(x : ℝ), y, z] + d = 0 →
    (q + point R x y z) i = 0

def Shift (R : Triple →ₗ[ℝ] (ι → ℝ)) (q : ι → ℤ) (f : Triple → ℝ) (d : ℤ) : Prop :=
  ∃ i, ShiftAt R q i f d

variable [Fintype ι]

theorem OrdinarySquare.shiftAt (hs : OrdinarySquare V F a b R)
    (q : ι → ℤ) (hi : SignedCopy R i f) : ∃ d, ShiftAt R q i f d := by
  rcases hi with he | he
  · refine ⟨q i, .inl he, fun x y z h ↦ ?_⟩
    rw [← he, ← hs.real_point] at h
    rw [Pi.add_apply, add_comm]
    exact_mod_cast (show ((point R x y z i : ℤ) : ℝ) + q i = 0 from h)
  · refine ⟨-q i, .inr he, fun x y z h ↦ ?_⟩
    have he' := congrFun (hs.real_point x y z) i
    rw [he] at he'
    change (point R x y z i : ℝ) = _ at he'
    rw [Pi.add_apply]
    apply Int.cast_injective (α := ℝ)
    push_cast at h ⊢
    linarith

theorem OrdinarySquare.shift (hs : OrdinarySquare V F a b R)
    (q : ι → ℤ) (hf : ∃ i, SignedCopy R i f) : ∃ d, Shift R q f d := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨d, hd⟩ := hs.shiftAt q hi
  exact ⟨d, i, hd⟩

/-- The lift conditions used in the four-corner argument. -/
structure Fiber (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) (a b : κ)
    (R : Triple →ₗ[ℝ] (ι → ℝ)) (q h : ι → ℤ) : Prop where
  square : OrdinarySquare V F a b R
  mem : realVec q ∈ V
  proj : Circuit (project V (rowSupport R)) (hide (rowSupport R) q)
  vertical : |h ⬝ᵥ point R 0 0 1| = 6
  bound : ∀ x y z : ℤ, Circuit V (q + point R x y z) →
    (F a ⬝ᵥ q + x = 0 ∨ F b ⬝ᵥ q + y = 0) ∧ |h ⬝ᵥ (q + point R x y z)| ≤ 2

namespace Fiber

variable (w : Fiber V F a b R q h)
include w

theorem base (hf : Shift R q f d) (hg : Shift R q g e) (hk : Shift R q k l)
    (x y z : ℤ) (hf' : f ![(x : ℝ), y, z] + d = 0)
    (hg' : g ![(x : ℝ), y, z] + e = 0) (hk' : k ![(x : ℝ), y, z] + l = 0)
    (hind : ∀ t : Triple, f t = 0 → g t = 0 → k t = 0 → t = 0) :
    Circuit V (q + point R x y z) := by
  obtain ⟨i, hi, hi'⟩ := hf
  obtain ⟨j, hj, hj'⟩ := hg
  obtain ⟨r, hr, hr'⟩ := hk
  apply circuitLift (S := rowSupport R)
  · rw [real_add]
    exact V.add_mem w.mem (w.square.point_mem _ _ _)
  · rw [hide_add, hide_eq_zero.mpr (w.square.point_support _ _ _), add_zero]
    exact w.proj
  · intro v hv hz
    obtain ⟨t, rfl⟩ := w.square.param hv
    rw [hind t ((hi.eq_zero t).mp (hz i (hi' _ _ _ hf')))
      ((hj.eq_zero t).mp (hz j (hj' _ _ _ hg')))
      ((hr.eq_zero t).mp (hz r (hr' _ _ _ hk'))), map_zero]

/-- The vertical change between two circuit lifts with the same a and b
must vanish. Its third-color value is both a multiple of six and at
most four in absolute value. -/
theorem uniqueHeight {x y z z' : ℤ} (hq : Circuit V (q + point R x y z))
    (hq' : Circuit V (q + point R x y z')) : z = z' := by
  have eq : q + point R x y z - (q + point R x y z') =
      (z - z') • point R 0 0 1 := by
    rw [add_sub_add_left_eq_sub]
    apply realVec_injective
    rw [real_sub, real_zsmul, w.square.real_point, w.square.real_point, w.square.real_point,
      ← map_smul, ← map_sub]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have b := abs_le.mp (w.bound _ _ _ hq).2
  have b' := abs_le.mp (w.bound _ _ _ hq').2
  have hv : |h ⬝ᵥ (q + point R x y z - (q + point R x y z'))| ≤ 4 := by
    rw [dotProduct_sub, abs_le]
    constructor <;> omega
  rw [eq, dotProduct_smul, smul_eq_mul, abs_mul, w.vertical] at hv
  by_contra hn
  have : 0 < |z - z'| := abs_pos.mpr (sub_ne_zero.mpr hn)
  omega

end Fiber
end GroupOptimization.TrimodularIP.Representatives

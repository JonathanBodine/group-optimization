import TrimodularIP.Representatives.Lattice

/-!
# Two-way and three-way TU splitting

The integer decomposition property needed in Appendix A follows by
rounding a single scaled point at a time. Each displayed equality on
coordinates divisible by the denominator is simultaneous.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {x y : ι → ℤ}

/-- Integral point of the nonnegative cone of a subspace. -/
def ConePoint (V : Submodule ℝ (ι → ℝ)) (x : ι → ℤ) : Prop :=
  realVec x ∈ V ∧ 0 ≤ x

namespace ConePoint

theorem add (hx : ConePoint V x) (hy : ConePoint V y) : ConePoint V (x + y) := by
  refine ⟨?_, add_nonneg hx.2 hy.2⟩
  rw [show realVec (x + y) = realVec x + realVec y by ext; simp]
  exact V.add_mem hx.1 hy.1

theorem sub (hx : ConePoint V x) (hy : ConePoint V y) (h : y ≤ x) :
    ConePoint V (x - y) := by
  refine ⟨?_, sub_nonneg.mpr h⟩
  rw [show realVec (x - y) = realVec x - realVec y by ext; simp]
  exact V.sub_mem hx.1 hy.1

variable [Fintype ι]

/-- A positive coordinate can be removed by peeling one primitive ray.
Both the peeled vector and the residual are nonnegative lattice points. -/
theorem peel_at (hv : UnitSpace V) (hx : ConePoint V x) {i : ι} (hi : x i ≠ 0) :
    ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧ ConePoint V (x - q) := by
  obtain ⟨q, hq, hc, hn⟩ := conformalAt hv.stable hx.1 (i := i) (by simpa using hi)
  have hp := nonneg_of_conforms (show 0 ≤ realVec x from fun j ↦ by simpa using hx.2 j) hc
  have hu (j : ι) : q j ≤ 1 := (abs_le.mp (hv.unit _ hq j)).2
  refine ⟨q, hq, hp, by have := hu i; have : 0 ≤ q i := hp i; omega,
    hx.sub ⟨hq.elementary.mem, hp⟩ ?_⟩
  intro j
  rcases (show 0 ≤ x j from hx.2 j).eq_or_lt with he | he
  · have hz := (hc j).1 (by simp [← he])
    have : q j = 0 := by simpa using hz
    exact (this.trans he).le
  · exact (hu j).trans he

/-- Rounding x/p preserves every coordinate on which x/p is integral. -/
theorem divide (hv : UnitSpace V) (hx : ConePoint V x) {p : ℤ} (hp : 1 ≤ p) :
    ∃ y, ConePoint V y ∧ ConePoint V (x - y) ∧
      ∀ i a, x i = p * a → y i = a := by
  let v := (p : ℝ)⁻¹ • realVec x
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith
  have hm : v ∈ V := V.smul_mem _ hx.1
  obtain ⟨y, hy, hb, _⟩ := hv.round hm 0
  have hnn (i : ι) : (0 : ℝ) ≤ x i := by exact_mod_cast (show 0 ≤ x i from hx.2 i)
  have hv' (i : ι) : v i = (x i : ℝ) / p := by simp [v, div_eq_inv_mul]
  have hn : ConePoint V y := by
    refine ⟨hy, fun i ↦ (Int.floor_nonneg.mpr ?_).trans (hb i).1⟩
    rw [hv']
    exact div_nonneg (hnn i) hpos.le
  refine ⟨y, hn, hx.sub hn (fun i ↦ (hb i).2.trans (Int.ceil_le.mpr ?_)), ?_⟩
  · rw [hv']
    exact div_le_self (hnn i) hp'
  · intro i a he
    have e : v i = (a : ℝ) := by
      rw [hv', he, Int.cast_mul, mul_div_cancel_left₀ _ hpos.ne']
    exact le_antisymm (by simpa [e] using (hb i).2) (by simpa [e] using (hb i).1)

/-- Appendix A, Step 1, two-way splitting. -/
theorem split_two (hv : UnitSpace V) (hx : ConePoint V x) :
    ∃ y z, ConePoint V y ∧ ConePoint V z ∧ x = y + z ∧
      ∀ i a, x i = 2 * a → y i = a ∧ z i = a := by
  obtain ⟨y, hy, hz, he⟩ := hx.divide hv (by decide : (1 : ℤ) ≤ 2)
  refine ⟨y, _, hy, hz, by abel, fun i a h ↦ ⟨he i a h, ?_⟩⟩
  rw [Pi.sub_apply, he i a h]
  omega

/-- Appendix A, Step 1, three-way splitting. -/
theorem split_three (hv : UnitSpace V) (hx : ConePoint V x) :
    ∃ y z w, ConePoint V y ∧ ConePoint V z ∧ ConePoint V w ∧ x = y + z + w ∧
      ∀ i a, x i = 3 * a → y i = a ∧ z i = a ∧ w i = a := by
  obtain ⟨y, hy, hrest, he⟩ := hx.divide hv (by decide : (1 : ℤ) ≤ 3)
  obtain ⟨z, w, hz, hw, hsum, hb⟩ := hrest.split_two hv
  refine ⟨y, z, w, hy, hz, hw, ?_, fun i a h ↦ ⟨he i a h, hb i a ?_⟩⟩
  · rw [add_assoc, ← hsum]
    abel
  · rw [Pi.sub_apply, he i a h]
    omega

end ConePoint
end GroupOptimization.TrimodularIP.Sites

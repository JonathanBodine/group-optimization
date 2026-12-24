import TrimodularIP.Representatives.Coordinates
import TrimodularIP.Representatives.Lattice

/-!
# Recognizing a circuit in a fiber

A lift of a primitive projected circuit is a circuit as soon as its zero
coordinates kill the directions internal to the fiber. This applies both
to coordinate sections and to the changed lifts in Appendix B.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {S : Set ι} {q r : ι → ℤ}

@[simp] theorem hide_add {A : Type} [AddGroup A] (S : Set ι) (x y : ι → A) :
    hide S (x + y) = hide S x + hide S y := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp] theorem hide_sub {A : Type} [AddGroup A] (S : Set ι) (x y : ι → A) :
    hide S (x - y) = hide S x - hide S y := by
  simp [sub_eq_add_neg]

@[simp] theorem hide_smul (S : Set ι) (t : ℝ) (x : ι → ℝ) :
    hide S (t • x) = t • hide S x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem hide_support {A : Type} [Zero A] (S : Set ι) (x : ι → A) :
    support (hide S x) = support x \ S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi, mem_support]

def hideInt (S : Set ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun := hide S
  map_zero' := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  map_add' := hide_add S

theorem real_sub (q r : ι → ℤ) : realVec (q - r) = realVec q - realVec r := by ext; simp

theorem real_add (q r : ι → ℤ) : realVec (q + r) = realVec q + realVec r := by ext; simp

theorem real_zsmul (t : ℤ) (q : ι → ℤ) : realVec (t • q) = (t : ℝ) • realVec q := by
  ext
  simp

variable [Fintype ι]

/-- A lift whose zero positions separate the hidden kernel is an
ordinary circuit. Primitivity follows from the visible projection. -/
theorem circuitLift (hm : realVec q ∈ V) (hp : Circuit (project V S) (hide S q))
    (hkill : ∀ z ∈ inside V S, (∀ i, q i = 0 → z i = 0) → z = 0) :
    Circuit V q := by
  have hn : realVec q ≠ 0 := by
    intro h
    apply hp.elementary.ne
    rw [← hide_realVec, h]
    exact hide_eq_zero.mpr (by simp)
  refine ⟨⟨hn, hm, ?_⟩, ?_⟩
  · intro y hy hy' hs
    have hsub : support (hide S y) ⊆ support (realVec (hide S q)) := by
      rw [← hide_realVec, hide_support, hide_support]
      exact fun i hi ↦ ⟨hs hi.1, hi.2⟩
    obtain ⟨t, ht⟩ := hp.elementary.line (hide_mem S hy) hsub
    have eq : y = t • realVec q := by
      apply sub_eq_zero.mp
      apply hkill
      · refine mem_inside.mpr ⟨V.sub_mem hy (V.smul_mem _ hm), hide_eq_zero.mp ?_⟩
        rw [hide_sub, hide_smul, hide_realVec, ht, sub_self]
      · intro i hi
        have hz : y i = 0 := by
          by_contra he
          exact hs he (by simp [hi])
        simp [hi, hz]
    have ht' : t ≠ 0 := by
      intro h
      apply hy'
      rw [eq, h, zero_smul]
    refine Set.Subset.antisymm hs fun i hi ↦ ?_
    change y i ≠ 0
    rw [eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht' hi
  · apply Nat.eq_one_of_dvd_one
    rw [← hp.primitive]
    refine Finset.dvd_gcd fun i hi ↦ ?_
    by_cases h : i ∈ S
    · simp [h]
    · rw [hide_of_notMem _ h]
      exact gcd_dvd hi

/-- A lattice vector on a primitive circuit line is an integral
multiple of that circuit. -/
theorem integerMultiple (hV : UnitSpace V) (hq : Circuit V q)
    (hr : realVec r ∈ V) (hs : support r ⊆ support q) :
    ∃ t : ℤ, r = t • q := by
  obtain ⟨i, hi⟩ := exists_coord hq.elementary.ne
  have hi' : q i ≠ 0 := by simpa using hi
  have bound := abs_le.mp (hV.unit _ hq i)
  obtain ⟨t, ht⟩ := hq.elementary.line hr (by simpa using hs)
  have ht' := congrFun ht i
  refine ⟨r i * q i, realVec_injective ?_⟩
  rw [real_zsmul, ht]
  suffices t = ((r i * q i : ℤ) : ℝ) by rw [this]
  rcases (show q i = 1 ∨ q i = -1 by omega) with e | e <;>
    simp [e] at ht' ⊢ <;> linarith

/-- Subtracting two circuits gives a circuit if the visible projection
of the second is a circuit and the chosen common coordinate cancels. -/
theorem subtractLift (hq : Circuit V q) (hr : Circuit V r)
    (hp : Circuit (project V (support q)) (hide (support q) r))
    {i : ι} (hi : q i ≠ 0) (he : r i = q i) : Circuit V (q - r) := by
  have hz : hide (support q) q = 0 := hide_eq_zero.mpr Set.Subset.rfl
  refine circuitLift (S := support q) ?_ ?_ ?_
  · rw [real_sub]
    exact V.sub_mem hq.elementary.mem hr.elementary.mem
  · rw [hide_sub, hz, zero_sub]
    exact hp.neg
  · intro z hz' hs
    obtain ⟨hm, hsub⟩ := mem_inside.mp hz'
    exact elementary_zero hq.elementary hm (by simpa using hsub)
      (show realVec q i ≠ 0 by simpa using hi) (hs i (by simp [he]))

end GroupOptimization.TrimodularIP.Representatives

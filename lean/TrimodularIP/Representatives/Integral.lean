import TrimodularIP.Representatives.Independent
import TrimodularIP.Sites.Matrix

/-!
# Integral coordinate minimizers

This proves the row-representation assertion of Lemma 2.1(a).
Within each independent support the representing row is unique.
There are finitely many such supports, so reduction to an independent
support also gives attainment for the sign-constrained problem.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a r x : ι → ℝ}

/-- An ambient extension of a linear form integral on the lattice of V. -/
def IntegralOn (V : Submodule ℝ (ι → ℝ)) (g : ι → ℝ) : Prop :=
  ∀ q : ι → ℤ, realVec q ∈ V → ∃ k : ℤ, g ⬝ᵥ realVec q = k

theorem realVec_dot (u v : ι → ℤ) :
    realVec u ⬝ᵥ realVec v = ↑(u ⬝ᵥ v) := by
  simp [dotProduct]

theorem integral_row (V : Submodule ℝ (ι → ℝ)) (h : ι → ℤ) : IntegralOn V (realVec h) :=
  fun q _ ↦ ⟨_, realVec_dot _ q⟩

/-- A coefficient in an independent representation is the evaluation on
a signed circuit with its distinguished entry oriented towards +1. -/
theorem IndependentPositions.evaluate (hS : IndependentPositions V (support r))
    (hV : UnitSpace V) {i : ι} (hi : r i ≠ 0) :
    ∃ q, Circuit V q ∧ q i = 1 ∧ r ⬝ᵥ realVec q = r i := by
  obtain ⟨q, hq, hn, hs⟩ := hS.circuit hV.stable (show i ∈ support r from hi)
  have he : r ⬝ᵥ realVec q = r i * (q i : ℝ) := by
    refine sum_eq_single_of_mem i (mem_univ _) fun j _ hji ↦ ?_
    by_cases hj : r j = 0
    · rw [hj, zero_mul]
    · simp [hs j hj hji]
  have hq' := abs_le.mp (hV.unit _ hq i)
  rcases (show q i = 1 ∨ q i = -1 by omega) with h | h
  · exact ⟨q, hq, h, by simpa [h] using he⟩
  · refine ⟨-q, hq.neg, by simp [h], ?_⟩
    rw [show realVec (-q) = -realVec q by ext; simp, dotProduct_neg, he]
    simp [h]

/-- Any independent real representation of an integral form is integral. -/
theorem IndependentPositions.integral (hS : IndependentPositions V (support r))
    (hV : UnitSpace V) (h : IntegralOn V r) : ∃ w : ι → ℤ, realVec w = r := by
  have pick (i : ι) : ∃ k : ℤ, r i = k := by
    by_cases hi : r i = 0
    · exact ⟨0, by simpa using hi⟩
    obtain ⟨q, hq, _, eq⟩ := hS.evaluate hV hi
    rw [← eq]
    exact h q hq.elementary.mem
  choose w hw using pick
  exact ⟨w, funext fun i ↦ (hw i).symm⟩

/-- The representative's magnitude is bounded by the original gain on
circuits. No estimate in terms of the original row's entries is needed. -/
theorem independent_bound {h w : ι → ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hV : UnitSpace V) (hs : IndependentPositions V (support w))
    (heq : ∀ v ∈ V, realVec w ⬝ᵥ v = realVec h ⬝ᵥ v)
    (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ M) (i : ι) : |w i| ≤ M := by
  by_cases hi : w i = 0
  · simpa [hi] using hM
  rw [← support_realVec] at hs
  obtain ⟨q, hq, _, eq⟩ := hs.evaluate hV (i := i) (by simpa using hi)
  rw [heq _ hq.elementary.mem, realVec_dot, realVec_apply] at eq
  rw [← Int.cast_injective (α := ℝ) eq]
  exact hb q hq

/-- Among representations obeying the prescribed weak signs, there is a
minimum-cost one with independent support. Including zero weights does not
require any compactness of the set of all representations. -/
theorem signedMinimum (V : Submodule ℝ (ι → ℝ)) (a x : ι → ℝ) (hx : 0 ≤ x) :
    ∃ r : ι → ℝ, Conforms r a ∧ (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) ∧
      IndependentPositions V (support r) ∧
      ∀ q, Conforms q a → (∀ v ∈ V, q ⬝ᵥ v = a ⬝ᵥ v) → cost r x ≤ cost q x := by
  classical
  let R := {r : ι → ℝ | Conforms r a ∧ (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) ∧
    IndependentPositions V (support r)}
  have inj : Injective (fun v : R ↦ support v.val) := by
    intro u v h
    change support u.val = support v.val at h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply u.property.2.2
    · intro i hi
      by_contra hn
      have hz : u.val i = 0 := not_ne_iff.mp hn
      have hz' : v.val i = 0 := not_ne_iff.mp (show i ∉ support v.val by rw [← h]; exact hn)
      exact hi (by simp [hz, hz'])
    · intro z hz
      rw [sub_dotProduct, u.property.2.1 _ hz, v.property.2.1 _ hz, sub_self]
  have fin : Finite R := Finite.of_injective _ inj
  obtain ⟨w, hw, he, _, hs⟩ := reduceSupport V a x hx
  obtain ⟨r, hr, hmin⟩ := Set.exists_min_image R (fun u ↦ cost u x)
    (Set.finite_coe_iff.mp fin) ⟨w, hw, he, hs⟩
  refine ⟨r, hr.1, hr.2.1, hr.2.2, fun q hc hq ↦ ?_⟩
  obtain ⟨u, hu, hz, hb, hi⟩ := reduceSupport V q x hx
  exact (hmin u ⟨hu.trans hc, fun z h ↦ (hz z h).trans (hq z h), hi⟩).trans hb

/-- Lemma 2.1(a), sign-constrained minimum on a TU subspace. All weak
signs and all zero positions of the supplied representation are respected. -/
theorem integralSignedMinimum (hV : UnitSpace V) (ha : IntegralOn V a) (hx : 0 ≤ x) :
    ∃ w : ι → ℤ, Conforms (realVec w) a ∧
      (∀ v ∈ V, realVec w ⬝ᵥ v = a ⬝ᵥ v) ∧ IndependentPositions V (support w) ∧
      ∀ q, Conforms q a → (∀ v ∈ V, q ⬝ᵥ v = a ⬝ᵥ v) → cost (realVec w) x ≤ cost q x := by
  obtain ⟨r, hr, he, hs, hmin⟩ := signedMinimum V a x hx
  have hi : IntegralOn V r := fun q hq ↦ by rw [he _ hq]; exact ha q hq
  obtain ⟨w, rfl⟩ := hs.integral hV hi
  rw [support_realVec] at hs
  exact ⟨w, hr, he, hs, hmin⟩

/-- Lemma 2.1(a), unconstrained minimum, including a primal maximizer
of the symmetric box problem for this integral row. -/
theorem integralBoxDuality (hV : UnitSpace V) (ha : IntegralOn V a) (hx : 0 ≤ x) :
    ∃ (z : ι → ℝ) (w : ι → ℤ), z ∈ V ∧ -x ≤ z ∧ z ≤ x ∧
      (∀ v ∈ V, realVec w ⬝ᵥ v = a ⬝ᵥ v) ∧ IndependentPositions V (support w) ∧
      cost (realVec w) x = a ⬝ᵥ z ∧ (∀ v ∈ V, -x ≤ v → v ≤ x → a ⬝ᵥ v ≤ a ⬝ᵥ z) ∧
      ∀ r, (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) → cost (realVec w) x ≤ cost r x := by
  obtain ⟨z, b, hz, hl, hu, he, hc, hmax, hmin⟩ := boxDuality V a x hx
  have hi : IntegralOn V b := fun q hq ↦ by rw [he _ hq]; exact ha q hq
  obtain ⟨w, _, hw, hs, hwmin⟩ := integralSignedMinimum hV hi hx
  have he' (v : ι → ℝ) (hv : v ∈ V) := (hw v hv).trans (he v hv)
  have eq := (hwmin b (.refl _) (fun _ _ ↦ rfl)).antisymm (hmin _ he')
  exact ⟨z, w, hz, hl, hu, he', hs, eq.trans hc, hmax,
    fun r hr ↦ eq.trans_le (hmin r hr)⟩

/-- Lemma 2.1(a), row assertions for the actual input equation matrix.
The domain of the quantification over competitors is all real rows. -/
theorem tuIntegralRepresentations [Fintype κ] {T : Matrix κ ι ℤ}
    (hT : T.IsTotallyUnimodular) (ha : IntegralOn (null T) a) (hx : 0 ≤ x) :
    ∀ signed : Bool, ∃ w : ι → ℤ,
      (signed → Conforms (realVec w) a) ∧
      (∀ v ∈ null T, realVec w ⬝ᵥ v = a ⬝ᵥ v) ∧ IndependentPositions (null T) (support w) ∧
      ∀ q, (signed → Conforms q a) →
        (∀ v ∈ null T, q ⬝ᵥ v = a ⬝ᵥ v) → cost (realVec w) x ≤ cost q x := by
  have hV := UnitSpace.of_null hT
  rintro (_ | _)
  · obtain ⟨_, w, _, _, _, he, hs, _, _, hm⟩ := integralBoxDuality hV ha hx
    exact ⟨w, by simp, he, hs, fun q _ hq ↦ hm q hq⟩
  · obtain ⟨w, hc, he, hs, hm⟩ := integralSignedMinimum hV ha hx
    exact ⟨w, fun _ ↦ hc, he, hs, fun q h hq ↦ hm q (h rfl) hq⟩

end GroupOptimization.TrimodularIP.Representatives

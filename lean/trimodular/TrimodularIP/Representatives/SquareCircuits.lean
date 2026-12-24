import TrimodularIP.Representatives.Square

/-!
# Integer directions on the square, Appendix B.2, Step 1

The three ordinary directions and one graph direction used in the proof
are primitive circuits. In particular, the bound on the last direction
comes from the *full* appended graph even when it need not be a base circuit.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b : κ} {R : Triple →ₗ[ℝ] (ι → ℝ)}
  {i : ι} {q : ι → ℤ} {f : Triple → ℝ}

theorem SignedCopy.eq_zero (h : SignedCopy R i f) (t : Triple) :
    R t i = 0 ↔ f t = 0 := by
  rcases h with h | h <;> simp [h]

theorem SignedCopy.abs (h : SignedCopy R i f) (t : Triple) :
    |R t i| = |f t| := by
  rcases h with h | h <;> simp [h]

/-- The three integer parameters for the ordinary kernel. -/
def point (R : Triple →ₗ[ℝ] (ι → ℝ)) (x y z : ℤ) : ι → ℤ :=
  fun i ↦ ⌊R ![(x : ℝ), y, z] i⌋

variable [Fintype ι]

theorem circuitOfUnit (hm : realVec q ∈ V) (hi : |q i| = 1)
    (hu : ∀ z ∈ V, z i = 0 → (∀ j, q j = 0 → z j = 0) → z = 0) : Circuit V q := by
  have hbound := abs_le.mp hi.le
  have hn : q i ≠ 0 := fun e ↦ by simp [e] at hi
  rcases (show q i = 1 ∨ q i = -1 by omega) with h | h
  · exact circuitOfZeroRows hm h hu
  · have hneg : realVec (-q) ∈ V := by
      rw [show realVec (-q) = -realVec q by ext; simp]
      exact V.neg_mem hm
    have h' := circuitOfZeroRows hneg (a := i) (by simp [h]) (by simpa using hu)
    simpa using h'.neg

namespace OrdinarySquare

variable (h : OrdinarySquare V F a b R)

include h

theorem real_point (x y z : ℤ) : realVec (point R x y z) = R ![(x : ℝ), y, z] := by
  ext i
  change (⌊R ![(x : ℝ), y, z] i⌋ : ℝ) = _
  have hs := h.rows i
  unfold SignedCopy at hs
  rcases hs with e|(e|e)|(e|e)|(e|e)|(e|e)|(e|e)|(e|e) <;> rw [e] <;> simp <;>
    norm_cast <;> simp <;> simp only [← Int.cast_neg, ← Int.cast_add, Int.floor_intCast]

theorem left_point (x y z : ℤ) : F a ⬝ᵥ point R x y z = x := by
  apply Int.cast_injective (α := ℝ)
  rw [← realVec_dot, h.real_point, h.left]
  rfl

theorem right_point (x y z : ℤ) : F b ⬝ᵥ point R x y z = y := by
  apply Int.cast_injective (α := ℝ)
  rw [← realVec_dot, h.real_point, h.right]
  rfl

theorem point_mem (x y z : ℤ) : realVec (point R x y z) ∈ V := by
  rw [h.real_point]
  exact h.mem _

theorem point_support (x y z : ℤ) : support (point R x y z) ⊆ rowSupport R := by
  rw [← support_realVec, h.real_point]
  exact support_param _ _

theorem point_zero (x y z : ℤ) (hi : SignedCopy R i f) :
    point R x y z i = 0 ↔ f ![(x : ℝ), y, z] = 0 := by
  rw [← hi.eq_zero, ← h.real_point]
  simp

theorem point_one (x y z : ℤ) (hi : SignedCopy R i f)
    (he : |f ![(x : ℝ), y, z]| = 1) : |point R x y z i| = 1 := by
  rw [← hi.abs, ← h.real_point] at he
  simp only [realVec] at he
  exact_mod_cast he

private theorem test (x y z : ℤ) (hi : |point R x y z i| = 1)
    (hu : ∀ t : Triple, R t i = 0 → (∀ j, point R x y z j = 0 → R t j = 0) →
      t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0) :
    Circuit V (point R x y z) := by
  apply circuitOfUnit (h.point_mem x y z) hi
  intro v hv hvi hv'
  have hs : support v ⊆ rowSupport R := by
    intro j hj
    apply h.point_support x y z
    exact fun e ↦ hj (hv' j e)
  obtain ⟨t, rfl⟩ := h.param (mem_inside.mpr ⟨hv, hs⟩)
  obtain ⟨h₀, h₁, h₂⟩ := hu t hvi hv'
  have he : t = 0 := by ext j; fin_cases j <;> assumption
  rw [he, map_zero]

theorem plus : Circuit V (point R 1 1 (-1)) := by
  obtain ⟨i, hi⟩ := h.corner00
  obtain ⟨j, hj⟩ := h.corner10
  obtain ⟨k, hk⟩ := h.corner01
  apply h.test _ _ _ (h.point_one _ _ _ hi (by norm_num))
  intro t hti hs
  have h₀ := (hi.eq_zero t).mp hti
  have h₁ := (hj.eq_zero t).mp (hs j ((h.point_zero _ _ _ hj).mpr (by norm_num)))
  have h₂ := (hk.eq_zero t).mp (hs k ((h.point_zero _ _ _ hk).mpr (by norm_num)))
  exact ⟨by linarith, by linarith, h₀⟩

theorem minus : Circuit V (point R 1 (-1) 0) := by
  obtain ⟨i, hi⟩ := h.corner10
  obtain ⟨j, hj⟩ := h.corner00
  obtain ⟨k, hk⟩ := h.corner11
  apply h.test _ _ _ (h.point_one _ _ _ hi (by norm_num))
  intro t hti hs
  have h₀ := (hi.eq_zero t).mp hti
  have h₁ := (hj.eq_zero t).mp (hs j ((h.point_zero _ _ _ hj).mpr (by norm_num)))
  have h₂ := (hk.eq_zero t).mp (hs k ((h.point_zero _ _ _ hk).mpr (by norm_num)))
  exact ⟨by linarith, by linarith, h₁⟩

theorem axis : Circuit V (point R 1 0 0) := by
  obtain ⟨i, hi⟩ := h.corner10
  obtain ⟨j, hj⟩ := h.corner00
  obtain ⟨k, hk⟩ := h.corner01
  apply h.test _ _ _ (h.point_one _ _ _ hi (by norm_num))
  intro t hti hs
  have h₀ := (hi.eq_zero t).mp hti
  have h₁ := (hj.eq_zero t).mp (hs j ((h.point_zero _ _ _ hj).mpr (by norm_num)))
  have h₂ := (hk.eq_zero t).mp (hs k ((h.point_zero _ _ _ hk).mpr (by norm_num)))
  exact ⟨by linarith, by linarith, h₁⟩

theorem vertical [Fintype κ] : Circuit (graph V F) (graphVec F (point R 0 0 1)) := by
  obtain ⟨i, hi⟩ := h.corner00
  apply circuitOfUnit (i := .inl i)
  · rw [real_graphVec]
    exact graphMap_mem _ (h.point_mem _ _ _)
  · exact h.point_one _ _ _ hi (by norm_num)
  · rintro _ ⟨v, hv, rfl⟩ hvi hs
    have hsub : support v ⊆ rowSupport R := by
      intro j hj
      apply h.point_support 0 0 1
      exact fun e ↦ hj (hs (.inl j) e)
    obtain ⟨t, rfl⟩ := h.param (mem_inside.mpr ⟨hv, hsub⟩)
    have h₀ : t 0 = 0 := (h.left t).symm.trans (hs (.inr a) (h.left_point 0 0 1))
    have h₁ : t 1 = 0 := (h.right t).symm.trans (hs (.inr b) (h.right_point 0 0 1))
    have h₂ : t 2 = 0 := (hi.eq_zero t).mp hvi
    have he : t = 0 := by ext j; fin_cases j <;> assumption
    rw [he, map_zero, map_zero]

theorem vertical_eq :
    point R 0 0 1 = (2 : ℤ) • point R 1 0 0 - point R 1 1 (-1) - point R 1 (-1) 0 := by
  apply realVec_injective
  rw [real_sub, real_sub, real_zsmul, h.real_point, h.real_point, h.real_point,
    h.real_point, ← map_smul, ← map_sub, ← map_sub]
  congr 1
  ext i
  fin_cases i <;> norm_num

end OrdinarySquare
end GroupOptimization.TrimodularIP.Representatives

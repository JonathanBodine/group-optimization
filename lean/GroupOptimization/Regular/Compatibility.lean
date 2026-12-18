import GroupOptimization.Regular.Factor
import GroupOptimization.Regular.Coordinates

/-!
# Transport of vanishing rows between normalized representations

Only labelled independence is needed to transport zero constraints. If
the corresponding rational rows had trivial kernel they would contain
a basis. In the TU representation this would contradict the nonzero
vector annihilated by those rows. Identity rows impose the support bound.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix
open scoped Classical

variable {p n : ℕ} {A M N : Mat ℚ p n} {T : Mat ℤ p n} {r : Fin n → Fin p}

/-- Two row representations of the same rank with exactly the same labelled
independent subsets agree on which ordered maximal minors vanish. -/
theorem same_bases (he : ∀ X, LinearIndepOn ℚ M X ↔ LinearIndepOn ℚ N X)
    {s : Fin n → Fin p} (hs : minor M s ≠ 0) : minor N s ≠ 0 := by
  have h := minor_injective hs
  rw [minor_ne_iff, ← linearIndepOn_range_iff h N, ← he]
  exact (linearIndepOn_range_iff h M).mpr (minor_ne_iff.mp hs)

private theorem support_pattern (hm : M.submatrix r id = 1)
    (hn : N.submatrix r id = 1) (he : ∀ X, LinearIndepOn ℚ M X ↔ LinearIndepOn ℚ N X)
    (i : Fin p) (j : Fin n) (h : N i j = 0) : M i j = 0 := by
  have entry (B : Mat ℚ p n) (hb : B.submatrix r id = 1) :
      minor B (Function.update r j i) = B i j := by
    have hr : minor B r ≠ 0 := by simp [minor, hb]
    rw [minor_update hr]
    simp [normalize, minor, hb]
  by_contra hne
  have hnon : minor M (Function.update r j i) ≠ 0 := by rwa [entry M hm]
  exact same_bases he hnon ((entry N hn).trans h)

private theorem lift_kernel (he : ∀ X, LinearIndepOn ℚ M X ↔ LinearIndepOn ℚ N X)
    (z : Vec ℚ n) (hz : z ≠ 0) :
    ∃ w : Vec ℚ n, w ≠ 0 ∧ ∀ i, (N *ᵥ z) i = 0 → (M *ᵥ w) i = 0 := by
  let X : Set (Fin p) := {i | (N *ᵥ z) i = 0}
  let B := M.submatrix (Subtype.val : X → Fin p) id
  by_contra! hbad
  have inj : Function.Injective B.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    obtain ⟨i, hi, hne⟩ := hbad v hn
    exact hne (congrFun hv ⟨i, hi⟩)
  obtain ⟨f, hf⟩ := (BinaryMatroids.independent_iff_square B).mp (Matrix.mulVec_injective_iff.mp inj)
  let s := fun j ↦ (f j).val
  have hs : minor M s ≠ 0 := hf
  have hs' := same_bases he hs
  apply hz
  apply Matrix.mulVec_injective_of_det_ne_zero (show (N.submatrix s id).det ≠ 0 from hs')
  rw [mulVec_zero]
  exact funext fun j ↦ (f j).property

private theorem lift_integral (hm : M.submatrix r id = 1)
    (ht : T.submatrix r id = 1)
    (he : ∀ X, LinearIndepOn ℚ M X ↔ LinearIndepOn ℚ (T.map fun z ↦ (z : ℚ)) X) :
    LiftsZeros T M := by
  intro z hz
  let z' : Vec ℚ n := fun j ↦ z j
  have hn : z' ≠ 0 := by
    intro h
    apply hz
    funext j
    exact (Int.cast_eq_zero (α := ℚ)).mp (congrFun h j)
  obtain ⟨w, hw, hzero⟩ := lift_kernel he z' hn
  have hl (i) (hi : (T *ᵥ z) i = 0) : (M *ᵥ w) i = 0 := by
    apply hzero
    simpa [Matrix.mulVec, dotProduct, z'] using congrArg (Int.castRingHom ℚ) hi
  refine ⟨w, hw, fun j hj ↦ ?_, hl⟩
  have h₁ : (T *ᵥ z) (r j) = z j := by
    change ((T.submatrix r id) *ᵥ z) j = _
    rw [ht, one_mulVec]
  have h₂ : (M *ᵥ w) (r j) = w j := by
    change ((M.submatrix r id) *ᵥ w) j = _
    rw [hm, one_mulVec]
  exact h₂.symm.trans (hl _ (h₁.trans hj))

/-- Forward direction of the mathematical scaling test. No TU representation
or basis for it is fixed in advance. -/
theorem RegularRows.scalable (hA : RegularRows A) (hr : minor A r ≠ 0) :
    Scalable (normalize A r) := by
  obtain ⟨T, ht, hb, he⟩ := hA.coordinates hr
  have hm := normalize_rows hr
  have hn : (T.map fun z ↦ (z : ℚ)).submatrix r id = 1 := by
    rw [submatrix_map, hb]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  apply Compatible.scalable (T := T)
  refine ⟨ht, fun i j ↦ ⟨?_, ?_⟩, lift_integral hm hb he⟩
  · exact fun h ↦ support_pattern hm hn he i j (by simp [h])
  · intro h
    exact (Int.cast_eq_zero (α := ℚ)).mp
      (support_pattern hn hm (fun X ↦ (he X).symm) i j h)

end GroupOptimization.Regular

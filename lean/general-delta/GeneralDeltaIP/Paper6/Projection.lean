import GeneralDeltaIP.Paper6.Cells
import GeneralDeltaIP.Paper1.Input

/-! # The projection onto a box space along its nonpivot coordinates

Each coordinate summand commutes with this projection, since pivot
restriction commutes with masking. Conversely, masking by a union of
its support components preserves the image. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP Pivot
open scoped Classical

variable {D g : ℕ} {I : S1.Box} (h : LocalCap I D g)

abbrev bare (I : S1.Box) : GeneralDeltaIP.Instance := ⟨I.N,I.r,I.A,0,0⟩

include h in
theorem raw : (bare I).Promised I.bound :=
  S1.Box.promise (D := Cap.rho I.space) (g := g)
    ⟨h.1,Cap.rho_le_iff.mp le_rfl,h.2.1⟩

def H : Mat ℚ I.N I.N :=
  overQ I.A * (overQ (block (raw h)))⁻¹ * overQ (selector (raw h))

theorem invertible : (overQ (block (raw h))).det ≠ 0 := by
  rw [← IP.Lattice.Inverse.detCast, ne_eq, Int.cast_eq_zero]
  exact nonsingular (raw h)

theorem product : overQ (selector (raw h)) * overQ I.A = overQ (block (raw h)) := by
  rw [block_eq]
  exact Matrix.map_mul.symm

theorem pivot : overQ (selector (raw h)) * H h = overQ (selector (raw h)) := by
  rw [H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, product h, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (invertible h)), Matrix.one_mul]

theorem onSpace (y : Vec ℚ I.N) : y ∈ I.space ↔ H h *ᵥ y = y := by
  rw [S1.Box.space, Cap.rowSpace_eq_range]
  change y ∈ LinearMap.range (overQ I.A).mulVecLin ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    change H h *ᵥ (overQ I.A *ᵥ x) = overQ I.A *ᵥ x
    rw [mulVec_mulVec, H, Matrix.mul_assoc, product h, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (invertible h)), Matrix.mul_one]
  intro e
  refine ⟨((overQ (block (raw h)))⁻¹ * overQ (selector (raw h))) *ᵥ y, ?_⟩
  rw [H, Matrix.mul_assoc, ← mulVec_mulVec] at e
  exact e

theorem image (y : Vec ℚ I.N) : H h *ᵥ y ∈ I.space := by
  rw [onSpace h, mulVec_mulVec]
  conv => lhs; lhs; lhs; rw [H]
  rw [Matrix.mul_assoc, pivot h]
  rfl

theorem selected (y : Vec ℚ I.N) (j : Fin I.r) :
    (overQ (selector (raw h)) *ᵥ y) j = y (rows (raw h) j) := by
  simp [selector, overQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]

theorem commute {S : Set (Fin I.N)} (hs : Summand I.space S) (y : Vec ℚ I.N) :
    H h *ᵥ S.indicator y = S.indicator (H h *ᵥ y) := by
  have e : overQ (selector (raw h)) *ᵥ (H h *ᵥ y) = overQ (selector (raw h)) *ᵥ y := by
    rw [mulVec_mulVec,pivot]
  have t : overQ (selector (raw h)) *ᵥ S.indicator y =
      overQ (selector (raw h)) *ᵥ S.indicator (H h *ᵥ y) := by
    ext j
    have a := congrFun e j
    rw [selected h,selected h] at a ⊢
    rw [Set.indicator, Set.indicator, a]
  conv => rhs; rw [← (onSpace h _).mp (hs _ (image h y))]
  rw [H, ← mulVec_mulVec, t, mulVec_mulVec]
  rfl

theorem support {S : Set (Fin I.N)} (hs : Summand I.space S)
    (i j : Fin I.N) (nz : H h i j ≠ 0) : i ∈ S ↔ j ∈ S := by
  have e := congrFun (commute h hs (Pi.single j 1)) i
  have single : S.indicator (Pi.single j (1:ℚ)) =
      if j ∈ S then Pi.single j (1:ℚ) else 0 := by
    ext k
    by_cases b : k = j
    · subst k
      by_cases hj : j ∈ S <;> simp [hj]
    by_cases hj : j ∈ S <;> simp [hj, b, Set.indicator]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [single, hi, hj, mulVec_single, nz] at e ⊢
  exact nz e.symm

theorem separates (i : Fin I.N) : Summand I.space (cell (H h) i) := by
  intro x hx
  rw [onSpace h] at hx ⊢
  ext j
  by_cases hj : j ∈ cell (H h) i
  · rw [Set.indicator_of_mem hj, ← congrFun hx j]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    by_cases e : H h j k = 0
    · simp [e]
    rw [Set.indicator_of_mem ((cell_edge _ i e).mp hj)]
  rw [Set.indicator_of_notMem hj]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : H h j k = 0
  · simp [e]
  rw [Set.indicator_of_notMem (mt (cell_edge _ i e).mpr hj),mul_zero]

theorem matrixCode {Ω : Type*} {E : Env Ω} {J : Ω → S1.Box}
    (v : ∀ i, LocalCap (J i) D g) (u : SP E (fun i ↦ .integerMatrix (J i).A)) :
    SP E (fun i ↦ .mat (H (v i))) := by
  have a : SP E (fun i ↦ .mat (overQ (J i).A)) := u
  have r := a.greedyOrder a.len.empty (fun i ↦ (raw (v i)).1)
  have b : SP E (fun i ↦ .mat (overQ (block (raw (v i))))) := a.pickRows r
  have p : SP E (fun i ↦ .mat (overQ (selector (raw (v i))))) := by
    refine (a.len.identityMatrix.pickRows r).congr fun i ↦ congrArg Value.mat ?_
    ext j k
    simp [selector, rows, overQ, Matrix.one_apply]
  exact (a.matrixMul (b.invertQ (fun i ↦ invertible (v i))) b.len).matrixMul p a.len

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

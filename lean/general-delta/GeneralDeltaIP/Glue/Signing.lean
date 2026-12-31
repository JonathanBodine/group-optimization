import GroupOptimization.Verifier.Parity

/-! # Row signings on arbitrary finite index types

This is Paper II's parity form of Ghouila–Houri, reindexed so that the
rows of a block matrix can be split into the two summands.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary.Glue

open Matrix Polyhedra Verifier

variable {I J : Type} [Fintype I]

/-- A signed sum of entries in column `j`. -/
def activity (A : Matrix I J ℤ) (u : I → ℤ) (j : J) : ℤ :=
  ∑ i, A i j * u i

theorem tu_iff_rows [Fintype J] (A : Matrix I J ℤ) :
    A.IsTotallyUnimodular ↔ ∀ x : I → ℤ, ∃ u : I → ℤ,
      (∀ i, Matches (u i) (x i)) ∧ ∀ j, Ternary (activity A u j) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let M := A.transpose.submatrix f.symm e.symm
  have hm : A.IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
    refine ⟨fun h ↦ h.transpose.submatrix _ _,fun h ↦ ?_⟩
    convert (h.submatrix f e).transpose using 1
    ext i j
    simp [M]
  refine hm.trans ((tu_iff_signing (A := M)).trans ?_)
  constructor
  · intro h x
    obtain ⟨u,hu,ha⟩ := h (x ∘ e.symm)
    refine ⟨u ∘ e,fun i ↦ by simpa using hu (e i),fun j ↦ ?_⟩
    have hj := ha (f j)
    rw [mulVec,dotProduct,← e.sum_comp] at hj
    simpa [M,activity] using hj
  · intro h x
    obtain ⟨u,hu,ha⟩ := h (x ∘ e)
    refine ⟨u ∘ e.symm,fun i ↦ by simpa using hu (e.symm i),fun j ↦ ?_⟩
    rw [mulVec,dotProduct,← e.sum_comp]
    simpa [M,activity] using ha (f.symm j)

/-- A pair of signed columns for which the sum of the two activities is
also ternary under every balanced row signing. -/
structure Compatible (A : Matrix I J ℤ) (a : Fin 2 → J) (e : Fin 2 → ℤ) : Prop where
  unit : ∀ k, e k = 1 ∨ e k = -1
  bound : ∀ u : I → ℤ, (∀ j, Ternary (activity A u j)) →
    Ternary (activity A u (a 0) * e 0 + activity A u (a 1) * e 1)

theorem ternary_scale {x s : ℤ} (hx : Ternary x) (hs : s = 1 ∨ s = -1) :
    Ternary (x * s) := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> unfold Ternary <;> decide

theorem matches_scale {x y s : ℤ} (h : Matches x y) (hs : s = 1 ∨ s = -1) :
    Matches (x * s) y := by
  refine ⟨ternary_scale h.1 hs,?_⟩
  rw [← h.2]
  rcases hs with rfl | rfl <;> rcases h.1 with h | h | h <;> rw [h] <;> decide

private theorem ternary_bounds (x : ℤ) : Ternary x ↔ -1 ≤ x ∧ x ≤ 1 := by
  unfold Ternary
  omega

/-- Each pair lies in the integer hexagon `|x|,|y|,|x+y| ≤ 1`. One choice
of relative sign keeps both combined coordinates ternary. -/
theorem align {x y : Fin 2 → ℤ} (hx : ∀ i, Ternary (x i)) (hy : ∀ i, Ternary (y i))
    (hs : Ternary (x 0 + x 1)) (ht : Ternary (y 0 + y 1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, Ternary (x i + y i * s) := by
  by_cases h : ∀ i, Ternary (x i + y i)
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨-1,Or.inr rfl,fun i ↦ ?_⟩
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hy₀ := hy 0
  have hy₁ := hy 1
  simp only [Fin.forall_fin_two,ternary_bounds] at h hs ht hx₀ hx₁ hy₀ hy₁
  rw [ternary_bounds,mul_neg_one]
  fin_cases i <;> simp <;> omega

end GroupOptimization.GeneralDeltaIP.Binary.Glue

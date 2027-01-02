import TrimodularIP.RepresentativeCode.SplitData
import TrimodularIP.RepresentativeCode.MinCode

/-! # The final representative on the retained exterior positions (§4.1) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Minimum

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical
open Toolkit Sites

variable {n m : ℕ}

/-- Row deletion presented on the old index set by zeroing deleted rows. -/
def retained (C : Mat ℤ n m) (U : Finset (Fin n)) : Mat ℤ n m :=
  Matrix.of fun i j ↦ if i ∈ U then 0 else C i j

theorem retained_tu {C : Mat ℤ n m} (h : C.IsTotallyUnimodular) (U : Finset (Fin n)) :
    (retained C U).IsTotallyUnimodular := by
  intro k I J hi hj
  let f : Fin k → ℤ := fun i ↦ if I i ∈ U then 0 else 1
  have he : (retained C U).submatrix I J = diagonal f * C.submatrix I J := by
    ext i j
    rw [diagonal_mul]
    by_cases hc : I i ∈ U <;> simp [retained, f, hc]
  apply (Polyhedra.sign_iff_abs_le _).mpr
  rw [he, det_mul, det_diagonal, abs_mul, Finset.abs_prod]
  by_cases hz : ∃ i, I i ∈ U
  · obtain ⟨i,hu⟩ := hz
    rw [prod_eq_zero (mem_univ i) (by simp [f,hu]),zero_mul]
    exact zero_le_one
  push Not at hz
  simpa [f,hz] using (Polyhedra.sign_iff_abs_le _).mp (h k I J hi hj)

theorem overQ_retained (C : Mat ℤ n m) (U : Finset (Fin n)) :
    overQ (retained C U) = erased (overQ C) U := by
  ext i j
  by_cases hi : i ∈ U <;> simp [retained,overQ,erased,hi]

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {V : ∀ u, Submodule ℝ (Fin (n u) → ℝ)}
    {C : ∀ u, Mat ℤ (n u) (m u)} {x h : ∀ u, Fin (n u) → ℤ}
    {U : ∀ u, Finset (Fin (n u))}

/-- Solve the final absolute-value problem on the projection. The returned
row explicitly vanishes on deleted coordinates. Its cost certificate
may use a projected vector that has no lift inside the original box. -/
theorem projectedCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hk : SP E (fun u ↦ .idx (m u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hx : SP E (fun u ↦ .integerVector (x u))) (ht : ∀ u, (C u).IsTotallyUnimodular)
    (he : ∀ u, columns (C u) = V u) (hx' : ∀ u, 0 ≤ x u)
    (hU : SP E (fun u ↦ .mask (U u))) (hw : ∀ u i, i ∈ U u → h u i = 0) :
    ∃ r : ∀ u, Fin (n u) → ℤ, SP E (fun u ↦ .integerVector (r u)) ∧
      ∀ u, (∀ i ∈ U u, r u i = 0) ∧
        (∀ v ∈ V u, realVec (r u) ⬝ᵥ v = realVec (h u) ⬝ᵥ v) ∧
        ∃ z ∈ project (V u) (U u), -realVec (x u) ≤ z ∧ z ≤ realVec (x u) ∧
          cost (realVec (r u)) (realVec (x u)) ≤ realVec (h u) ⬝ᵥ z := by
  have hc' : SP E (fun u ↦ .integerMatrix (retained (C u) (U u))) := by
    have hq : SP E (fun u ↦ .mat (overQ (C u))) := hc
    change SP E (fun u ↦ .mat (overQ (retained (C u) (U u))))
    simp only [overQ_retained]
    exact eraseCode hq hU hk
  have he' (u : Ω) : columns (retained (C u) (U u)) = project (V u) (U u) := by
    rw [← image_columns,overQ_retained,image_erased,image_columns,he u]
  obtain ⟨r,hr,hr'⟩ := absoluteCode hc' hk hh hx (fun u ↦ retained_tu (ht u) _) he' hx'
  refine ⟨_, hideCode hU hr, fun u ↦ ?_⟩
  obtain ⟨eq,z,hz,hl,hu,hv⟩ := hr' u
  refine ⟨fun i hi ↦ by simp [hide, hi], ?_, z, hz, hl, hu, le_trans ?_ hv⟩
  · intro v hm
    rw [← hide_realVec,hide_dot,eq _ (mem_project.mpr ⟨v,hm,rfl⟩),← hide_dot]
    have hz' : hide (U u) (realVec (h u)) = realVec (h u) := by
      ext i
      by_cases hi : i ∈ U u
      · simp [hide,hi,hw u i hi]
      · simp [hide,hi]
    rw [hz']
  · refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by simpa using hx' u i)
    by_cases hi : i ∈ U u <;> simp [hide,hi]

end GroupOptimization.TrimodularIP.RepresentativeCode.Minimum

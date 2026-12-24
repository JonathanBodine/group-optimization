import TrimodularChallenges.UnitProgram
import TrimodularIP.Reduction.Query

/-!
Passing a split unit box to a solver with ordered rows.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix
open scoped Classical

variable {ι κ : Type} {n : ℕ} (X : UnitBox ι n)

/-- Renumber rows for a call. No linear transformation of the variables
is involved. -/
def reindexRows (e : κ ≃ ι) : UnitBox κ n :=
  ⟨X.Q.submatrix e id,X.a ∘ e,e ⁻¹' X.fixed⟩

theorem reindex_feasible (e : κ ≃ ι) (v : Fin n → ℝ) :
    (X.reindexRows e).Feasible v ↔ X.Feasible v := by
  constructor
  · rintro ⟨h,g⟩
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact h j
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact g j
  rintro ⟨h,g⟩
  exact ⟨fun i ↦ h (e i),fun i ↦ g (e i)⟩

theorem reindex_optimum (e : κ ≃ ι) (w : Fin n → ℤ) (o) :
    (X.reindexRows e).Optimum w o ↔ X.Optimum w o := by
  cases o <;> simp only [Optimum,reindex_feasible]

theorem reindex_admissible [Fintype ι] [Fintype κ] (e : κ ≃ ι) (h : X.Admissible) :
    (X.reindexRows e).Admissible := by
  obtain ⟨f,hf⟩ := full_iff.mp h.1
  refine ⟨full_iff.mpr ⟨e.symm ∘ f,?_⟩,fun g ↦ h.2 (e ∘ g)⟩
  have he : (X.reindexRows e).Q.submatrix (e.symm ∘ f) id = X.Q.submatrix f id := by
    ext; simp [reindexRows]
  unfold orderedDet
  rwa [he]

end GroupOptimization.TrimodularIP.UnitBox

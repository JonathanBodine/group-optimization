import GeneralDeltaIP.Contract.Promise
import GeneralDeltaIP.Reuse.RegularAdapter
import GroupOptimization.GroupConstrainedIP.RegularRows

/-! # The bounded-rank deletion case for every fixed Δ

Paper II, Theorem 1.5, supplies the optimization program and the recognition
step. The integer input contains no group data, basis or deletion witness.
-/

namespace GroupOptimization.GeneralDeltaIP

open IP GroupConstrainedIP

variable {Δ k : ℕ}

/-- The intermediate rational solver also allows deficient column rank.
Its minor bound is then on minors of order rank. -/
theorem solvesRationalOn_regularAfter (hΔ : 1 ≤ Δ) (k : ℕ) :
    SolvesRationalOn fun I ↦ RankMinors I.A Δ ∧ RegularAfter I.A k := by
  obtain ⟨q,solve⟩ := regularRows Δ k hΔ
  obtain ⟨d,e,run⟩ := solve Unit
  exact Program.of_labelled ⟨q,d,e,fun I h ↦
    run (Program.labelled I) (AddEquiv.refl Unit) h.1 h.2⟩

/-- The program is uniform over all dimensions and all deletions satisfying
the fixed rank bound, including empty matrices and empty objectives. -/
theorem regularSolverAt (hΔ : 1 ≤ Δ) (k : ℕ) : RegularSolverAt Δ k :=
  Program.of_rational (P := fun I ↦ I.Promised Δ ∧ I.RegularAfter k)
    (solvesRationalOn_regularAfter hΔ k) (fun _ h ↦ h.1.1)
    (fun _ h ↦ ⟨h.1.rankMinors,h.2⟩)

/-- Apply the same program to any subclass certified by a structural proof. -/
theorem RegularSolverAt.restrict {P : Instance → Prop} (solve : RegularSolverAt Δ k)
    (h : ∀ I, I.Promised Δ → P I → I.RegularAfter k) :
    SolvesOn fun I ↦ I.Promised Δ ∧ P I :=
  SolvesOn.restrict solve fun I hi ↦ ⟨hi.1,h I hi.1 hi.2⟩

end GroupOptimization.GeneralDeltaIP

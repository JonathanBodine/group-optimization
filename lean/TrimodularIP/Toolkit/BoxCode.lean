import TrimodularIP.Toolkit.BoxSolve

/-! # Deterministic strongly polynomial integer optimization on a TU box -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

theorem integralProgram (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .fractions (integralCost (z i))) := by
  refine hz.both (hz.len.vector fun D _ _ ↦ ?_)
  exact (Run.oneQ D).congr fun i ↦ by simp [integralCost]

theorem constraintsProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .integerMatrix (boxMatrix (A i))) := by
  have hi : SP E (fun i ↦ .integerMatrix (1 : Mat ℤ (n i) (n i))) :=
    hn.identityMatrix.congr fun i ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (n i) (n i))
      by ext; simp [overQ,Matrix.one_apply])
  exact stackProgram (stackProgram hA (minus hA)) (stackProgram hi (minus hi))

theorem boxProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (ha : SP E (fun i ↦ .integerVector (a i))) (hb : SP E (fun i ↦ .integerVector (b i)))
    (hl : SP E (fun i ↦ .integerVector (l i))) (hu : SP E (fun i ↦ .integerVector (u i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) (ht : ∀ i, (A i).IsTotallyUnimodular)
    (hf : ∀ i, (boundedActivities (K := ℚ) (A i) (a i) (b i) (l i) (u i)).Nonempty) :
    SP E (fun i ↦ .integerVector (optimum (ht i) (hf i) (c i))) := by
  have h := resultProgram certified.2 (constraintsProgram hA hl.len)
    (integralProgram (appendProgram (appendProgram hb (negProgram ha))
      (appendProgram hu (negProgram hl)))) (integralProgram hc)
  choose X Y he hz using fun i ↦ (output (ht i) (hf i) (c i)).choose_spec.2
  have hx := (h.congr he).snd.fst.fractionValues
  exact hx.congr fun i ↦ congrArg Value.rats (hz i).symm

end GroupOptimization.TrimodularIP.Toolkit

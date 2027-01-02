import TrimodularIP.Timing.Cost

/-!
Arithmetic and word-size control for the lexicographic objective.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {P : ∀ u, Label (Fin (m u)) (n u)} {c : ∀ u, Fractions (m u)}

theorem scaledCode (hc : SP E (fun u ↦ .fractions (c u))) :
    SP E (fun u ↦ .integerVector (scaled (c u))) := by
  have hv := clearProgram hc
  have hk := hv.len.castQ.addQ (.oneQ E)
  refine hv.len.vector fun D l hi ↦ ?_
  exact (((hk.pull l).mulQ ((hv.pull l).entry hi)).addQ (.oneQ D)).congr fun _ ↦
    by simp [scaled]

theorem vecMulCode {w : ∀ u, Vec ℤ (m u)} {A : ∀ u, Mat ℤ (m u) (n u)}
    (hw : SP E (fun u ↦ .integerVector (w u)))
    (hA : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerVector (w u ᵥ* A u)) := by
  refine hn.vector fun D l hj ↦ ?_
  change SP D (fun j ↦ .rat (↑(∑ i, w j.1 i * A j.1 i j.2) : ℚ))
  simp only [Int.cast_sum,Int.cast_mul]
  refine (hw.pull l).len.sumQ fun F t hi ↦ ?_
  have row := (hA.pull (t.trans l)).get (i := fun i ↦ i.2) hi
  exact ((hw.pull (t.trans l)).entry hi).mulQ
    (row.entry (j := fun i ↦ i.1.2) (hj.pull t))

theorem objectiveCode
    (hA : SP E (fun u ↦ .integerMatrix (P u).D)) (hn : SP E (fun u ↦ .idx (n u)))
    (hc : SP E (fun u ↦ .fractions (c u))) :
    SP E (fun u ↦ .fractions (Short.integers ((P u).objective (c u)))) := by
  have ones : SP E (fun u ↦ .rats (fun _ : Fin (n u) ↦ (↑(1 : ℕ) : ℚ))) :=
    hn.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp
  exact (vecMulCode (scaledCode hc) hA hn).both ones

end GroupOptimization.TrimodularIP.Label

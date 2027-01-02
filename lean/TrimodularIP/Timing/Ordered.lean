import TrimodularIP.Timing.Reindex
import TrimodularIP.Timing.Slots
import TrimodularIP.Timing.WindowCode

/-!
Layout of a split unit box in the row order of the binary solver.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n r : ℕ} (S : Strip (Fin m) n) (p : Fin r → Fin m)

def ordered := (S.box p).reindexRows finSumFinEquiv.symm

def mainRows (M : Mat ℤ m n) (p : Fin r → Fin m) (i : Fin m) :=
  Fin.append (M i) (fun j ↦ if p j = i then (-1 : ℤ) else 0)

def privateRows (n : ℕ) (i : Fin r) :=
  Fin.append (fun _ : Fin n ↦ (0 : ℤ)) (fun j ↦ if j = i then 1 else 0)

theorem ordered_matrix :
    (ordered S p).Q = Matrix.of (Fin.append (mainRows S.M p) (privateRows n)) := by
  ext i j
  induction i using Fin.addCases <;>
    simp [ordered,UnitBox.reindexRows,Strip.box,splitMatrix,mainRows,privateRows]
  induction j using Fin.addCases <;> simp

theorem ordered_offset :
    (ordered S p).a = Fin.append (-S.l) (fun _ : Fin r ↦ (0 : ℤ)) := by
  ext i
  induction i using Fin.addCases <;> simp [ordered,UnitBox.reindexRows,Strip.box]

theorem ordered_fixed :
    (fun i ↦ decide (i ∈ (ordered S p).fixed)) =
      Fin.append (fun i ↦ decide (S.k i = 0)) (fun _ : Fin r ↦ false) := by
  ext i
  induction i using Fin.addCases <;> simp [ordered,UnitBox.reindexRows,Strip.box]

theorem ordered_solution (w : Fin n → ℤ) (o) :
    (ordered S p).Optimum (Strip.pad r w) o ↔ (S.box p).Optimum (Strip.pad r w) o :=
  UnitBox.reindex_optimum _ _ _ _

end GroupOptimization.TrimodularIP.Short.Translation

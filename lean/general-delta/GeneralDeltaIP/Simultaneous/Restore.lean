import GeneralDeltaIP.Simultaneous.Select
import GeneralDeltaIP.AvoidSites.Results

/-! # Deleting both states along a selected path and restoring it -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}

theorem Displays.delete (h : Displays f D) (X : Finset V) :
    Displays f (spanIn D {v | v.1 ∉ X}) :=
  ⟨fun _ _ a ↦ h.1 a.1,fun _ _ a ↦ ⟨h.2 a.1,a.2.2,a.2.1⟩⟩

theorem Samples.cons {A : Fin (m+1) → Finset (State V)} {l : List (State V)}
    (sheet : ∀ i, Sheet (A i)) (first : RegularPath D (A 0) l)
    (rest : Samples (spanIn D {v | v.1 ∉ used l}) (fun i : Fin m ↦ A i.succ)) :
    Samples D A := by
  obtain ⟨L,path,dis⟩ := rest
  have ok (i : Fin m) := regularOutside (sheet _) (path i)
  refine ⟨Fin.cons l L,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ j => simpa only [Fin.cons_succ] using (ok j).1
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at *
  · exact (ne rfl).elim
  · exact (ok _).2.symm
  · exact (ok _).2
  exact dis (fun e ↦ ne (congrArg Fin.succ e))

end GroupOptimization.GeneralDeltaIP.Flow

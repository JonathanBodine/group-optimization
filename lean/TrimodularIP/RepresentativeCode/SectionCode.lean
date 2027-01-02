import TrimodularIP.RepresentativeCode.Section

/-! # Computing the normalized integer lift matrix -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ u, Mat ℚ (m u) (n u)}
    {I : ∀ u, Finset (Fin (m u))}

theorem coeffCode (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (coeff (A u))) := by
  have hk := ha.greedyOrder ha.len.empty (fun _ ↦ rfl)
  have w : SP E (fun u ↦ .mat (Resign.reduced (A u))) := ha.pickRows hk
  have t := w.transposed hn
  have inv := (w.matrixMul t w.len).invertQ fun u ↦ Resign.reduced_gram (A u)
  exact (t.matrixMul inv w.len).matrixMul (ha.len.identityMatrix.pickRows hk) ha.len

theorem sectionCode (ha : SP E (fun u ↦ .mat (A u))) (hi : SP E (fun u ↦ .mask (I u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (sectionMatrix (A u) (I u))) := by
  have h := restrictCode ha hi hn
  have hk := h.greedyOrder hi.len.empty (fun _ ↦ rfl)
  have hr := ha.matrixMul (coeffCode (eraseCode ha hi hn) hn) ha.len
  have hc := (inverseCode h hn).matrixMul (hr.pickRows hk) ha.len
  refine ha.len.vec fun D l hj ↦ (ha.len.pull l).vector fun F k ht ↦ ?_
  exact ((((hr.pull l).line hj).pull k).entry ht).subQ ((((hc.pull l).line hj).pull k).entry ht)

theorem liftCode (ha : SP E (fun u ↦ .mat (A u))) (hi : SP E (fun u ↦ .mask (I u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hv : ∀ u, UnitSpace (image (A u))) :
    SP E (fun u ↦ .integerMatrix (liftMatrix (A u) (I u) (hv u))) :=
  (sectionCode ha hi hn).congr fun u ↦ congrArg Value.mat (liftQ _ _ (hv u)).symm

end GroupOptimization.TrimodularIP.RepresentativeCode

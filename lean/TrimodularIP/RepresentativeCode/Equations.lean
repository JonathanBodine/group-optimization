import TrimodularIP.RepresentativeCode.Inverse

/-! # Polynomial computation of TU equations from rational columns -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

theorem dual_image {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    UnitSpace (image (Resign.project Aᵀ)) := by
  rw [image_project,← orth_image]
  exact hv.dual

def equations {A : Mat ℚ m n} (hv : UnitSpace (image A)) :=
  (integralColumns (dual_image hv))ᵀ

theorem equationsTU {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    (equations hv).IsTotallyUnimodular := (integralTU _).transpose

theorem equationsNull {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    null (equations hv) = image A := by
  rw [equations,← orth_columns_eq_null,integralRange,image_project,← orth_image,
    Projection.orth_twice hv.stable]

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ u, Mat ℚ (m u) (n u)}

theorem inverseCode (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (inverseColumns (A u))) := by
  have hk := ha.greedyOrder ha.len.empty (fun _ ↦ rfl)
  have w : SP E (fun u ↦ .mat (Resign.reduced (A u))) := ha.pickRows hk
  have t := w.transposed hn
  have inv := (w.matrixMul t w.len).invertQ fun u ↦ Resign.reduced_gram (A u)
  exact (ha.matrixMul t w.len).matrixMul inv w.len

theorem integralCode (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hv : ∀ u, UnitSpace (image (A u))) :
    SP E (fun u ↦ .integerMatrix (integralColumns (hv u))) :=
  (inverseCode ha hn).congr fun u ↦ congrArg Value.mat (integralQ (hv u)).symm

theorem equationsCode (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hv : ∀ u, UnitSpace (image (A u))) :
    SP E (fun u ↦ .integerMatrix (equations (hv u))) := by
  have h := Resign.projectProgram (ha.transposed hn) ha.len
  have hx := integralCode h ha.len (fun u ↦ dual_image (hv u))
  have hq : SP E (fun u ↦ .mat (overQ (integralColumns (dual_image (hv u))))) := hx
  exact hq.transposed h.matrixRank

end GroupOptimization.TrimodularIP.RepresentativeCode

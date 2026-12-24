import TrimodularIP.RepresentativeCode.RowMinimum

/-! # A uniform program for the minimum row subroutine -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical


open Toolkit GroupConstrainedIP.Certificates
namespace Minimum

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {P N : ∀ u, Finset (Fin (n u))}
    {C : ∀ u, Mat ℤ (n u) (m u)} {x h : ∀ u, Fin (n u) → ℤ} {M : Ω → ℤ}

theorem limitCode (hp : SP E (fun u ↦ .mask (P u))) (hm : SP E (fun u ↦ .rat (M u))) :
    SP E (fun u ↦ .integerVector (limit (P u) (M u))) := by
  refine hp.len.vector fun D l hi ↦ ?_
  exact (((hp.pull l).mem hi).iteQ (hm.pull l) (Run.zeroQ D)).congr fun _ ↦ by simp [limit]

theorem transposeCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hk : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ .integerMatrix (C u)ᵀ) := by
  have hq : SP E (fun u ↦ .mat (overQ (C u))) := hc
  exact hq.transposed hk

theorem productCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    {y : ∀ u, Fin (m u) → ℤ} (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .integerVector (C u *ᵥ y u)) := by
  have hq : SP E (fun u ↦ .mat (overQ (C u))) := hc
  refine hc.len.vector fun D l hi ↦ ?_
  exact (((hq.pull l).line hi).dot (hy.pull l)).congr fun _ ↦ by
    simp [overQ,mulVec,dotProduct]

theorem solveCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hk : SP E (fun u ↦ .idx (m u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hn : SP E (fun u ↦ .mask (N u)))
    (hm : SP E (fun u ↦ .rat (M u))) (hx : SP E (fun u ↦ .integerVector (x u)))
    (ht : ∀ u, (C u).IsTotallyUnimodular) (ex : ∀ u, ∃ w, Fits (C u) (h u) (P u) (N u) (M u) w) :
    SP E (fun u ↦ .integerVector (solve (ht u) (ex u) (x u))) := by
  have a := transposeCode (stackProgram hc (minus hc)) hk
  have b := productCode (transposeCode hc hk) hh
  have l := appendProgram (limitCode hp hm) (limitCode hn hm)
  have r := appendProgram (negProgram hx) (negProgram hx)
  have y := boxProgram a b b (zeroProgram l.len) l r (fun u ↦ twiceTU (ht u))
    (fun u ↦ feasible (ex u))
  refine hx.len.vector fun D t hi ↦ ?_
  have p := (y.pull t).entry (j := fun (u : Steps n) ↦ u.2.castAdd (n u.1)) hi
  have q := (y.pull t).entry (j := fun (u : Steps n) ↦ Fin.natAdd (n u.1) u.2) ((hx.len.pull t).add hi)
  exact (p.subQ q).congr fun _ ↦ by simp [solve,combine,score,caps,twice]

end Minimum

end GroupOptimization.TrimodularIP.RepresentativeCode

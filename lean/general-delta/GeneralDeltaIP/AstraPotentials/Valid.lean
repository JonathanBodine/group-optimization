import GeneralDeltaIP.AstraPotentials.Stretch
import GeneralDeltaIP.AstraPotentials.Convention

/-! # Equivalent bounded systems for signed readings and table traces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


namespace ReadBlock

variable (J : ReadBlock)

theorem endpoints (i : Fin J.s) :
    |J.l i| ≤ (J.A.height J.extra : ℤ) ∧
      |J.l i + J.len i| ≤ (J.A.height J.extra : ℤ) := by
  have a := J.A.entryHeight J.extra (finProdFinEquiv (0,i) : Fin (2 * J.s))
  have b := J.A.entryHeight J.extra (finProdFinEquiv (1,i) : Fin (2 * J.s))
  simpa [extra] using And.intro a b

theorem valid_iff (h : confined J.valid) (x : Vec ℤ J.n) :
    J.part.valid x ↔ J.valid x := by
  constructor
  · intro u
    exact ⟨Limits.original u.1,u.2⟩
  intro v
  refine ⟨Limits.enclosed (A := J.A) (t := J.extra) h v.1 ?_,v.2⟩
  intro y ok eq
  refine ⟨ok,fun i ↦ ?_⟩
  have a := abs_le.mp (J.endpoints i).1
  have b := abs_le.mp (J.endpoints i).2
  have r := v.2 i
  rwa [eq (J.R i) (abs_le.mpr (by constructor <;> omega))]

end ReadBlock

namespace TableBlock

variable (J : TableBlock)

theorem coordinate (i : Fin J.s) (j : Fin (J.T i).m) (k : Fin 3) :
    |(J.T i).q j k| ≤ (J.A.height J.extra : ℤ) := by
  have a := J.A.entryHeight J.extra ((Fintype.equivFin J.Slot) ⟨i,j,k⟩)
  have e := congrArg (fun u : J.Slot ↦ |(J.T u.1).q u.2.1 u.2.2|)
    ((Fintype.equivFin J.Slot).symm_apply_apply ⟨i,j,k⟩)
  exact e.symm.trans_le a

theorem valid_iff (h : confined fun x ↦ ∃ y, J.valid x y) (x : J.block.Point) :
    J.block.feasible x ↔ J.valid x.1 x.2 := by
  constructor
  · intro u
    exact ⟨Limits.original u.1,fun j ↦ (u.2 j).trans (cycle J.block j x.1).symm⟩
  intro v
  have a (i) : (J.T i).q (x.2 i) = J.block.key i x.1 :=
    (v.2 i).trans (cycle J.block _ x.1)
  refine ⟨Limits.enclosed (A := J.A) (t := J.extra) h v.1 ?_,a⟩
  intro y ok eq
  refine ⟨x.2,ok,fun i ↦ ?_⟩
  refine Eq.trans ?_ (cycle J.block i y).symm
  funext k
  have e := congrFun (a i) k
  refine e.trans (eq (J.p i (k+1),J.p i k) ?_).symm
  exact (congrArg abs e.symm).trans_le (J.coordinate _ _ _)

end TableBlock

end GroupOptimization.GeneralDeltaIP.Astra.Potentials

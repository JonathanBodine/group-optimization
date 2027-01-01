import GeneralDeltaChallenges.AstraTraceBases
import GeneralDeltaChallenges.AstraPrepare
import GeneralDeltaIP.Paper6.ArityWingPrice

/-! # Theorem 11.3(ii). The charges are the consecutive increments of the channel readings. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open Paper.S6.Charts

theorem jump {n r : ℕ} (A : Mat ℤ r n) (x : Fin n → ℚ) (i : Fin (r+1)) :
    (overQ (increments A) *ᵥ x) i =
      (if h : i.val < r then (overQ A *ᵥ x) ⟨i.val,h⟩ else 0) -
      (if _h : i.val = 0 then 0 else (overQ A *ᵥ x) ⟨i.val-1,by omega⟩) := by
  by_cases hi : i.val < r <;> by_cases hz : i.val = 0 <;>
    simp only [mulVec,dotProduct,overQ,increments,map_apply,of_apply,
      dite_false,dite_eq_left,hi] <;>
    simp only [dite_false,dite_eq_left,hz] <;>
    simp [sub_mul,sum_sub_distrib,Finset.sum_neg_distrib]

theorem summation {n r : ℕ} (A : Mat ℤ r n) (h : r ≤ 2) (x : Fin n → ℚ) (a : Fin (r+1) → ℚ) :
    (fun i : Fin r ↦ a i.castSucc - a i.succ) ⬝ᵥ (overQ A *ᵥ x) =
      ∑ i, (overQ (increments A) *ᵥ x) i * a i := by
  simp_rw [jump]
  unfold dotProduct
  interval_cases r <;>
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] <;>
    norm_num [Fin.castSucc,Fin.succ] <;> ring

theorem traces : Traces := by
  intro w n s U b hu
  refine ⟨?_,read_part b hu⟩
  intro x
  ext j
  have h := congrArg (fun row ↦ dotProduct row x) (read_part b hu (Pi.single j 1))
  rw [← dotProduct_mulVec,← dotProduct_mulVec,single_dotProduct,one_mul] at h
  refine h.trans ?_
  refine (summation U.A hu.1 x (fun i ↦ price (Pi.single j 1) (b (U.sites i)))).trans ?_
  simp [price,Finset.sum_apply,intVec]

end GroupOptimization.GeneralDeltaIP.Astra.Three

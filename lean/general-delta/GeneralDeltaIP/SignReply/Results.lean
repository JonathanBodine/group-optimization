import GeneralDeltaChallenges.SignCode
import GeneralDeltaIP.BinaryAffine.Results
import GeneralDeltaIP.SignSuffices.Results
import GeneralDeltaIP.SignPairRatio.Results
import GeneralDeltaIP.SignRelative.Results
import GeneralDeltaIP.SignEquations.Results
import GeneralDeltaIP.SignMasked.Results

/-! # Correctness of one row of the reconstructed signing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem pairSuffices : PairSuffices := pairSuffices_of masked pairRatio

theorem reply_ok : Reply := by
  intro r n B S
  refine ⟨signs_write _ _,?_⟩
  rintro ⟨x,hx,tu⟩
  have exists_admit : ∃ v, Admits S (Test B S) v := by
    obtain ⟨v,eq⟩ := exists_write hx
    refine ⟨v,(relative B S v).mp ?_⟩
    rw [eq]
    exact fun a _ b _ _ ↦ masked _ tu _ a b
  have iff := equations_ok S (Test B S) exists_admit
  apply (pairSuffices B S x _ hx (signs_write _ _) tu).mp
  apply (relative B S _).mpr
  apply (iff _).mpr
  apply BinaryCode.affine
  obtain ⟨v,hv⟩ := exists_admit
  exact ⟨v,(iff v).mp hv⟩

end GroupOptimization.GeneralDeltaIP.SignTable

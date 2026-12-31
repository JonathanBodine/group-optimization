import GeneralDeltaIP.BinaryAffine.Results
import GeneralDeltaIP.SignEquationsCode.Results

/-! # Reading the signs from the computed binary solution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem writeCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {v : ∀ i, Fin (n i) → ZMod 2}
    (live : SP E (fun i ↦ .mask (S i))) (bits : SP E (fun i ↦ BinaryCode.vector (v i))) :
    SP E (fun i ↦ .integerVector (write (S i) (v i))) := by
  refine live.len.vector fun D l j ↦ ?_
  have neg := (bits.pull l).get (i := fun u ↦ u.2) j
  have sign := neg.ite (Run.oneQ D).negQ (Run.oneQ D)
  refine (((live.pull l).mem j).ite sign (Run.zeroQ D)).congr fun i ↦ ?_
  simp only [write]
  split_ifs <;> simp_all only [not_not,Int.cast_zero,Int.cast_one,Int.cast_neg]

theorem replyCode : ReplyCode := by
  intro Ω E n S T live data
  exact writeCode live (BinaryCode.affineCode live.len (equationsCode live data))

end GroupOptimization.GeneralDeltaIP.SignTable

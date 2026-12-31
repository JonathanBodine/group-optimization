import GeneralDeltaChallenges.ActualCode
import GeneralDeltaIP.CoreFind.Active

/-! # A uniform size measure for relation repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

structure Job where
  N : ℕ
  m : ℕ
  b : ℕ
  A : Matrix (Fin N) (Fin m) ℤ
  B : Matrix (Fin b) (Fin N) ℤ
  simple : ∀ e, Simple (A e)

def Job.size (I : Job) := I.N + I.m + I.b
def Job.input (I : Job) := request I.A I.B

theorem inputWords : Time Job.size (fun I ↦ I.input.words) := by
  have n : Time Job.size Job.N := Small.base.mono fun i ↦ by unfold Job.size; omega
  have m : Time Job.size Job.m := Small.base.mono fun i ↦ by unfold Job.size; omega
  have b : Time Job.size Job.b := Small.base.mono fun i ↦ by unfold Job.size; omega
  have arow := (m.add m).add (.const 1)
  have brow := (n.add n).add (.const 1)
  have matA := ((n.mul arow).add n).add (.const 1)
  have matB := ((b.mul brow).add b).add (.const 1)
  simp only [Job.input,request,raw,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact ((Small.const 4).add ((((m.add (.const 1)).add matA).add (.const 1)).add
    matB |>.add (.const 1))).add (.const 1)

end GroupOptimization.GeneralDeltaIP.Actual

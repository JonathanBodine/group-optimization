import GeneralDeltaChallenges.RegularSearch
import GeneralDeltaIP.PathSize.Results
import GeneralDeltaIP.SignFinish.Results

/-! # Turning a binary procedure on valid shore requests into a program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (pre : ∀ {n}, Space n → Finset (Fin n) → Prop) where
  n : ℕ
  A : Mat n
  S : Finset (Fin n)
  valid : pre (space A) S

variable {pre : ∀ {n}, Space n → Finset (Fin n) → Prop}

private def Request.src (u : Request (@pre)) := query u.A u.S

private theorem requestTime : Time (@Request.n (@pre)) (fun i ↦ size i.src) := by
  have dim : Time (@Request.n (@pre)) Request.n := Small.base
  have mask : Time (@Request.n (@pre)) (fun i ↦ size (.mask i.S)) := by
    have words : Time (@Request.n (@pre)) (fun i ↦ (Value.mask i.S).words) := by
      simp only [Value.mask,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one]
      exact (dim.add dim).add (.const 1)
    exact words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  exact PathSize.pair (SignTable.sourceTime (A := Request.A) dim dim) mask

theorem finishRequest {P : ∀ {n}, Space n → Finset (Fin n) → Value → Prop}
    {pre : ∀ {n}, Space n → Finset (Fin n) → Prop}
    (run : ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))}, Binary src (fun i ↦ query (A i) (S i)) →
      (∀ i, pre (space (A i)) (S i)) → Procedure src (fun i ↦ P (space (A i)) (S i))) :
    property (@P) (@pre) := by
  have arg : Binary (@Request.src (@pre)) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (run (A := Request.A) (S := Request.S) arg Request.valid)
  have words : Time (@Request.n (@pre)) (fun u ↦ u.src.words) :=
    requestTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.n Request.src words) y := exec.rescale requestTime
  obtain ⟨q,a,b,accept⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_} A S h ↦ accept ⟨_,A,S,h⟩⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular

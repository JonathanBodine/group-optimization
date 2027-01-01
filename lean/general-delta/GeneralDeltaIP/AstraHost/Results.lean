import GeneralDeltaIP.AstraHost.Large
import GeneralDeltaIP.AstraHost.Small
import GeneralDeltaIP.AstraHost.Global

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Ungrounded systems with arbitrarily many blocks -/

namespace Block

variable {v m : ℕ} (B : Block v m)

def job : ∀ {v m : ℕ}, Block v m → ¬m ≤ 3 → Initial
  | _,0,_,h => (h (Nat.zero_le _)).elim
  | v,m+1,B,h => ⟨v,m,by omega,B⟩

theorem job_code (h : ¬ m ≤ 3) : (B.job h).B.code = B.code := by
  cases m
  · omega
  rfl

def result : Family v :=
  if h : m ≤ 3 then Family.unchanged B else
    let a := B.job h
    (show a.v = v by dsimp [a]; cases m; omega; rfl) ▸ a.family

theorem result_code (h : ¬ m ≤ 3) : B.result.code = (B.job h).family.code := by
  rw [result,dite_eq_right h]
  cases m
  · omega
  rfl

theorem correct : B.result.Valid B ∧ B.result.Transfers B := by
  rw [result]
  split
  · exact ⟨Family.valid_unchanged B (by assumption), Family.transfer_unchanged B⟩
  rename_i h
  cases m
  · omega
  exact ⟨(B.job h).valid,(B.job h).transfers⟩

end Block

namespace Code

variable {Ω : Type} {E : Env Ω} {v m : Ω → ℕ} {B : ∀ u, Block (v u) (m u)}

theorem result (h : SP E (fun u ↦ (B u).code)) :
    SP E (fun u ↦ (B u).result.code) := by
  refine (h.snd.fst.le (Run.const E 3)).branchOn ?_ ?_
  · intro D l
    exact (unchanged (B := fun u ↦ B u.1) (h.pull l)).congr fun u ↦ by
      rw [Block.result,dite_eq_left u.2]
  intro D l
  let i (u : {u // ¬ m u ≤ 3}) := (B u.1).job u.2
  have p : SP D (fun u ↦ (i u).B.code) :=
    (h.pull l).congr fun u ↦ ((B u.1).job_code u.2).symm
  have q := large (i := i) p
  exact q.congr fun u ↦ ((B u.1).result_code u.2).symm

end Code

theorem split : Split := by
  have a : Binary System.input System.input := Act.arg _ rfl
  have b : Binary System.input (fun S ↦ .vec S.t (fun i ↦ (S.B i).result.code)) := by
    refine Binary.map a.fst a.snd.snd fun _ x ↦ x.len.vec fun D l i ↦ ?_
    exact Code.result (E := D) (B := fun j ↦ j.1.B j.2) ((x.pull l).get i)
  exact bitRun_iff.mpr (Procedure.iff_binary.mpr ⟨_,b,fun S ↦
    ⟨fun i ↦ (S.B i).result,S.correct _ (fun i ↦ (S.B i).correct.1)
      (fun i ↦ (S.B i).correct.2),rfl⟩⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Host

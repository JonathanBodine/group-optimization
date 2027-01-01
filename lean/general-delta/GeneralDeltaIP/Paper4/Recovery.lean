import GeneralDeltaChallenges.Paper4Recovery
import GeneralDeltaIP.TerminalShorten.Results
import GeneralDeltaIP.TerminalStrong.Results
import GeneralDeltaIP.RegularFromCap.Results

/-! # Programs on the two input representations in Section 4.1 -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open GroupSFM GroupSFM.Machine GroupConstrainedIP RecoverRegular Certificates
open TrimodularIP.Program TrimodularIP.Margin
open private register_size from GeneralDeltaIP.Pricing.Size

private structure Task (D : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace H) ≤ D
  full : LinearIndependent ℚ (overQ H).row

variable {D : ℕ}

private def Task.dim (i : Task D) := i.r + i.n
private def Task.src (i : Task D) := capSource i.H

private theorem Task.words : Time (@Task.dim D) (fun i ↦ i.src.words) := by
  have r : Time (@Task.dim D) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.dim D) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Task.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)

private def Task.accept (i : Task D) (y : Value) :=
  ∃ M : Matrix (Fin i.r) (Fin i.n) ℤ, y = .integerMatrix M ∧
    LinearIndependent ℚ (overQ M).row ∧ Cap.rowSpace M = Cap.rowSpace i.H ∧
    (∀ j k, |M j k| ≤ (D.factorial * D : ℕ)) ∧
    y.words ≤ 2*i.n*i.n + 2*i.n + 1 ∧ y.width ≤ (D.factorial * D).size + 2

private theorem Task.ok (i : Task D) {s : ℕ} (M : Matrix (Fin s) (Fin i.n) ℤ)
    (rows : s ≤ i.n) (ind : LinearIndependent ℚ (overQ M).row)
    (bound : ∀ j k, |M j k| ≤ (D.factorial * D : ℕ))
    (eq : Cap.rowSpace M = Cap.rowSpace i.H) : i.accept (.integerMatrix M) := by
  have same : s = i.r := by
    have h := congrArg (fun L : Submodule ℚ (Fin i.n → ℚ) ↦ Module.finrank ℚ L) eq
    change Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ M).row)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ i.H).row)) at h
    simpa only [finrank_span_eq_card ind,finrank_span_eq_card i.full,Fintype.card_fin] using h
  subst s
  refine ⟨M,rfl,ind,eq,bound,?_,?_⟩
  · simp only [Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    nlinarith
  exact Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ register_size (bound j k)

theorem shortBasis : ShortBasis := by
  intro D _
  let E := make (@Task.dim D) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ data ↦ ?_
    obtain ⟨s,M,code,ok⟩ := Terminals.shorten D (H := @Task.H D) data Task.cap
    exact ⟨_,code.snd.snd,fun i ↦ Task.ok i (M i) (ok i).1 (ok i).2.1
      (ok i).2.2.1 (ok i).2.2.2⟩
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim D) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun {_ _} H ind cap ↦ run ⟨_,_,H,cap,ind⟩⟩

theorem regularRecovery : RegularRecovery :=
  ⟨RecoverRegular.explicit_ok,RecoverRegular.ridge⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4

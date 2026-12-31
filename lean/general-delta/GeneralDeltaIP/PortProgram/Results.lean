import GeneralDeltaChallenges.PortProgram
import GeneralDeltaIP.PortMatch.Results
import GeneralDeltaIP.PortMake.Results
import GeneralDeltaIP.PortCharts.Results
import GeneralDeltaIP.PortEquations.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Compiling a common signing without prescribing the column signs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program

theorem locateOf (build : MakeRules) (solve : EquationCode) : Locate := by
  intro Ω E r s u v n A B C D dim a b c d ex
  obtain ⟨T,code,ok⟩ := build (A := A) (B := B) dim a b
    fun i ↦ (ex i).imp (fun _ h ↦ h.1)
  obtain ⟨U,code',ok'⟩ := build (A := C) (B := D) dim c d
    fun i ↦ (ex i).imp (fun _ h ↦ h.2)
  obtain ⟨X,out,hx⟩ := solve (T := T) (U := U) dim code code' (fun i ↦
    (ex i).imp (fun X h ↦ ⟨(ok i X).mp h.1,(ok' i X).mp h.2⟩))
  exact ⟨X,out,fun i ↦ ⟨(ok i _).mpr (hx i).1,(ok' i _).mpr (hx i).2⟩⟩

private theorem appendCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {a : ∀ i, Fin (n i) → ℤ}
    (data : SP E (fun i ↦ .integerMatrix (T i))) (top : SP E (fun i ↦ .integerVector (a i))) :
    SP E (fun i ↦ .integerMatrix (append (T i) (a i))) := by
  refine (data.prepend top).congr fun _ ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases <;> rfl

private structure Task where
  n : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  T : Matrix (Fin r) (Fin n) ℤ
  a : Fin n → ℤ
  b : Fin n → ℤ
  Q : Matrix (Fin u) (Fin n) ℤ
  P : Matrix (Fin v) (Fin n) ℤ
  exists_sign : ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧
    Matches X (Cap.rowSpace (twin T a b)) (Cap.rowSpace P)

private def Task.dim (i : Task) := i.n + i.r + i.u + i.v
private def Task.src (i : Task) := request i.T i.a i.b i.Q i.P
private def Task.accept (i : Task) (y : Value) :=
  ∃ X, Matches X (Cap.rowSpace i.T) (Cap.rowSpace i.Q) ∧
    Matches X (Cap.rowSpace (twin i.T i.a i.b)) (Cap.rowSpace i.P) ∧ y = .mask X.toFinset

private theorem Task.words : Time Task.dim (fun i ↦ i.src.words) := by
  have n : Time Task.dim Task.n := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have r : Time Task.dim Task.r := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have u : Time Task.dim Task.u := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have v : Time Task.dim Task.v := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have row := (n.add n).add (.const 1)
  have mat := fun {p} (h : Time Task.dim p) ↦ ((h.mul row).add h).add (.const 1)
  have pair := fun {p q} (h : Time Task.dim p) (k : Time Task.dim q) ↦ (h.add k).add (.const 1)
  simp only [Task.src,request,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact pair (.const (Value.pair (.idx 1) (.rat 1)).words) (pair (n.add (.const 1))
    (pair (mat r) (pair row (pair row (pair (mat u) (mat v))))))

theorem makeRules : MakeRules := makeRulesOf charts ruleCode

theorem locate : Locate := locateOf makeRules equationCode

theorem program : Program := by
  let E := make Task.dim Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    have T := data.snd.fst
    have a := data.snd.snd.fst
    have b := data.snd.snd.snd.fst
    have both := data.snd.snd.snd.snd
    have twinData := appendCode (T := fun i : Task ↦ append i.T i.b) (a := Task.a)
      (appendCode (T := Task.T) (a := Task.b) T b) a
    obtain ⟨X,c,s⟩ := locate (A := Task.T) (B := Task.Q)
      (C := fun i ↦ twin i.T i.a i.b) (D := Task.P)
      data.fst T both.fst twinData both.snd Task.exists_sign
    exact ⟨_,c,fun i ↦ ⟨_,(s i).1,(s i).2,rfl⟩⟩
  obtain ⟨_,code,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Task.dim) (src := Task.src)
    (h := Task.words) (accept := Task.accept) code ok
  refine ⟨q,d,e,?_⟩
  intro n r u v T a b Q P tu link c d' sub eq eq'
  exact run ⟨n,r,u,v,T,a,b,Q,P,layoutMatch T a b _ _ tu link c d' sub eq eq'⟩

end GroupOptimization.GeneralDeltaIP.PortSign

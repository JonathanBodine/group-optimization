import GeneralDeltaChallenges.FlowFixed
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.Tape.Tables

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {E : Env Ω}
  {G H : Type} {g h : ℕ} {κ : Type}

theorem groupBranch (e : Fin g ≃ G) {x : Ω → G} {body : G → Ω → Value}
    (key : SP E (fun i ↦ .groupIndex e (x i))) (rows : ∀ a, SP E (body a)) :
    SP E (fun i ↦ body (x i) i) := by
  let := Fintype.ofEquiv _ e
  refine Run.finiteBranch (key := x) (body := body) (fun a ↦ ?_) rows
  exact (key.eq (Run.const E (e.symm a).val)).iff fun _ ↦
    Fin.ext_iff.symm.trans e.symm.injective.eq_iff

theorem groupMap (e : Fin g ≃ G) (d : Fin h ≃ H) (f : G → H) {x : Ω → G}
    (key : SP E (fun i ↦ .groupIndex e (x i))) :
    SP E (fun i ↦ .groupIndex d (f (x i))) :=
  groupBranch e (body := fun a _ ↦ .groupIndex d (f a)) key fun _ ↦ Run.const E _

theorem groupMap₂ (e : Fin g ≃ G) (f : G → G → G) {x y : Ω → G}
    (a : SP E (fun i ↦ .groupIndex e (x i))) (b : SP E (fun i ↦ .groupIndex e (y i))) :
    SP E (fun i ↦ .groupIndex e (f (x i) (y i))) :=
  groupBranch e (body := fun u i ↦ .groupIndex e (f u (y i))) a fun u ↦ groupMap e e (f u) b

theorem finiteProcedure [Fintype κ] [DecidableEq κ] {ok : Ω → Value → Prop} {key : Ω → κ}
    (test : ∀ a, Binary src (fun i ↦ .bit (decide (key i = a))))
    (solve : ∀ a, Procedure (fun i : {u // key u = a} ↦ src i.1) (fun i ↦ ok i.1)) :
    Procedure src ok := by
  suffices go : ∀ S : Finset κ, ∀ {Ξ : Type} (π : Ξ → Ω), (∀ i, key (π i) ∈ S) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)) from
    go univ id fun _ ↦ mem_univ _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Ξ π sub
    exact ⟨.divide,0,0,fun i ↦ False.elim (notMem_empty _ (sub i))⟩
  | @insert a S _ ih =>
    intro Ξ π sub
    refine Procedure.branch (C := fun i ↦ key (π i) = a) ((test a).pull π) ?_ ?_
    · exact (solve a).pull fun i : {u : Ξ // key (π u) = a} ↦ ⟨π i.1,i.2⟩
    exact ih (fun i : {u : Ξ // ¬key (π u) = a} ↦ π i.1) fun i ↦ (mem_insert.mp (sub i.1)).resolve_left i.2

theorem finiteBinary [Fintype κ] [DecidableEq κ] {out : Ω → Value} {key : Ω → κ}
    (test : ∀ a, Binary src (fun i ↦ .bit (decide (key i = a))))
    (solve : ∀ a, Binary (fun i : {u // key u = a} ↦ src i.1) (fun i ↦ out i.1)) :
    Binary src out := by
  have h : Procedure src (fun i v ↦ v = out i) :=
    finiteProcedure test fun a ↦ (solve a).result fun _ ↦ rfl
  exact bitData_iff.mp h

end GroupOptimization.GeneralDeltaIP.Flow.Tables

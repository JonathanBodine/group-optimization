import GeneralDeltaIP.Paper1.ClipCode

/-! # Decoding a bounded answer with an optional saved recession ray -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open TrimodularIP.Program
open scoped Classical

namespace Local.Cut

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}

def status {k : ℕ} : LinearReply k → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded .. => 2

def fields {k : ℕ} : LinearReply k → Value
  | .infeasible => .bit false
  | .optimal x => .fractions x
  | .unbounded x y d => .pair (.fractions x) (.pair (.fractions y) (.integerVector d))

def answer {k : ℕ} (a : LinearReply k) (z : Vec ℤ k) : Answer k :=
  match a with
  | .unbounded _ _ d => .unbounded z d
  | _ => .optimal z

theorem answerCode {a : ∀ i, LinearReply (n i)} {x : ∀ i, Vec ℤ (n i)}
    (ha : SP E (fun i ↦ (a i).encode)) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .ipAnswer (answer (a i) (x i))) := by
  have tagged : SP E (fun i ↦ .pair (.idx (status (a i))) (fields (a i))) :=
    ha.congr fun i ↦ by cases a i <;> rfl
  apply (tagged.fst.eq (Run.const E 2)).branchOn
  · intro B t
    have shape (i : {i // status (a i) = 2}) : ∃ x y d, a i.1 = .unbounded x y d := by
      have h := i.property
      cases he : a i.val <;> simp_all [status]
    choose u v d he using shape
    have body : SP B (fun i ↦ .pair (.fractions (u i))
        (.pair (.fractions (v i)) (.integerVector (d i)))) :=
      (tagged.snd.pull t).congr fun i ↦ by rw [he]; rfl
    exact ((Run.yes B).both ((Run.yes B).both ((hx.pull t).both body.snd.snd))).congr
      fun i ↦ by rw [he]; rfl
  intro B t
  refine ((Run.yes B).both ((Run.no B).both (hx.pull t))).congr fun i ↦ ?_
  have h := i.property
  cases he : a i.val <;> first | rfl | simp [he, status] at h

variable {D : ℕ} {J : Ω → Center.Data} {F : ∀ i, Cut (J i) D}

theorem finishCode {z : ∀ i, Answer (J i).n} (a : SP E (fun i ↦ (J i).input))
    (f : SP E (fun i ↦ (F i).input)) (q : SP E (fun i ↦ .ipAnswer (z i)))
    (ok : ∀ i, (F i).query.problem.Correct (z i)) :
    SP E (fun i ↦ .ipAnswer (finish (J := J i) (F i).a (F i).lo (z i))) := by
  have shape (i) : ∃ (b : Bool) (x : Vec ℤ (J i).n), z i = if b then .optimal x else .infeasible := by
    have h := ok i
    cases he : z i with
    | infeasible => exact ⟨false,0,rfl⟩
    | optimal x => exact ⟨true,x,rfl⟩
    | unbounded x d =>
      rw [he] at h
      have dz : d = 0 := funext fun j ↦ le_antisymm (h.2.1.1.2.2 j _ rfl) (h.2.1.1.2.1 j _ rfl)
      have e : evaluate (whole (clearVec (J i).c)).val d < 0 := h.2.2
      rw [dz] at e
      simp [evaluate] at e
  choose b x he using shape
  have tagged : SP E (fun i ↦ .pair (.bit (b i))
      (if b i then .pair (.bit false) (.integerVector (x i)) else .bit false)) :=
    q.congr fun i ↦ by rw [he]; cases b i <;> rfl
  apply tagged.fst.holds.branchOn
  · intro B t
    have body : SP B (fun i ↦ .pair (.bit false) (.integerVector (x i.1))) :=
      (tagged.snd.pull t).congr fun i ↦ ite_eq_left i.2
    have l := (limitsCode (F := F) a f).1
    exact (answerCode (f.fst.pull t) (body.snd.addHeights (l.pull t))).congr fun i ↦ by
      rw [he, ite_eq_left i.2]
      cases (F i.val).a <;> rfl
  intro B _
  exact ((Run.no B).both (Run.no B)).congr fun i ↦ by rw [he, ite_eq_right i.2]; rfl

end Local.Cut

end GroupOptimization.GeneralDeltaIP.Paper.S1

import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxInitial

/-! # Projection of answers after adjoining variables -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.AnswerProjection

open GroupSFM.Machine Polyhedra IP
open scoped Classical

variable {n p : ℕ}

def front (y : Vec ℤ (n + p)) : Vec ℤ n :=
  y ∘ Fin.castAdd p

def project : Answer (n + p) → Answer n
  | .infeasible => .infeasible
  | .optimal y => .optimal (front y)
  | .unbounded y d => .unbounded (front y) (front d)

variable {Ω : Type*} {E : Env Ω}

theorem takeFront {n r : Ω → ℕ}
    {y : ∀ u, Vec ℤ (n u + r u)} (hn : SP E (fun u ↦ .idx (n u)))
    (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .integerVector (front (y u))) :=
  hn.vec fun _ l hi ↦ (hy.pull l).get (i := fun i ↦ i.2.castAdd (r i.1)) hi

theorem restore {n r : Ω → ℕ}
    {a : ∀ u, Answer (n u + r u)} (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .ipAnswer (a u))) :
    SP E (fun u ↦ .ipAnswer (project (a u))) := by
  have shape (u) : ∃ (b c : Bool) (y z : Vec ℤ (n u + r u)),
      a u = if b then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases a u with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose b c y z e using shape
  let payload := fun u ↦ if c u then (Value.integerVector (y u)).pair (.integerVector (z u))
    else Value.integerVector (y u)
  have reply : SP E (fun u ↦ .pair (.bit (b u))
      (if b u then .pair (.bit (c u)) (payload u) else .bit false)) :=
    ha.congr fun u ↦ by rw [e]; unfold payload; cases b u <;> cases c u <;> rfl
  apply reply.fst.holds.branchOn
  · intro D l
    have ok : SP D (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply ok.fst.holds.branchOn
    · intro F t
      have pair : SP F (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull t).congr fun i ↦ ite_eq_left i.2
      have len := hn.pull (t.trans l)
      have x := takeFront (E := F) (y := fun i ↦ y i.1.1) len pair.fst
      have d := takeFront (E := F) (y := fun i ↦ z i.1.1) len pair.snd
      exact ((Run.yes F).both ((Run.yes F).both (x.both d))).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    intro F t
    have point : SP F (fun i ↦ .integerVector (y i.val.val)) :=
      (ok.snd.pull t).congr fun i ↦ ite_eq_right i.2
    have x := takeFront (E := F) (y := fun i ↦ y i.1.1) (hn.pull (t.trans l)) point
    exact ((Run.yes F).both ((Run.no F).both x)).congr fun i ↦ by
      rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [e, ite_eq_right i.2]; rfl

end GroupOptimization.GroupConstrainedIP.AnswerProjection

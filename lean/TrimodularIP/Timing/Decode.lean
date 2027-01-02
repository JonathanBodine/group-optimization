import TrimodularIP.Timing.Invoke
import GroupOptimization.GroupConstrainedIP.Programs.Answers

/-!
Restoring the translated integral vector and its original coordinates.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n r : Ω → ℕ}
    {U : ∀ i, Mat ℤ (n i) (n i)} {a : ∀ i, Option (Vec ℤ (n i))}

theorem unpackCode {x : ∀ i, Option (Vec ℤ (n i))}
    (hn : SP E (fun i ↦ .idx (n i))) (hx : SP E (fun i ↦ vectorReply (x i))) :
    SP E (fun i ↦ .bit (x i).isSome) ∧
    SP E (fun i ↦ .integerVector ((x i).getD 0)) := by
  have hh : SP E (fun i ↦ .pair (.bit (x i).isSome)
      ((x i).elim (.bit false) (fun y ↦ .integerVector y))) :=
    hx.congr fun i ↦ by cases x i <;> rfl
  refine ⟨hh.fst,(hh.fst.holds.ite hh.snd hn.zeroHeights).congr fun i ↦ ?_⟩
  cases x i <;> rfl

theorem translateCode {s : ∀ i, Vec ℤ (n i)}
    {x : ∀ i, Option (Vec ℤ (n i+r i))}
    (hr : SP E (fun i ↦ .idx (r i)))
    (hs : SP E (fun i ↦ .integerVector (s i))) (hx : SP E (fun i ↦ vectorReply (x i))) :
    SP E (fun i ↦ vectorReply ((x i).map fun z ↦ s i + Strip.restrict z)) := by
  obtain ⟨flag,h⟩ := unpackCode (hs.len.add hr) hx
  have hy := AnswerProjection.takeFront hs.len h
  have hz : SP E (fun i ↦ .integerVector (s i + Strip.restrict ((x i).getD 0))) := by
    refine hs.len.vector fun _ f j ↦ ?_
    exact (((hs.pull f).entry j).addQ ((hy.pull f).entry j)).congr fun _ ↦
      by simp [Strip.restrict,AnswerProjection.front]
  refine (flag.holds.ite ((Run.yes E).both hz) ((Run.no E).both (Run.no E))).congr fun i ↦ ?_
  cases x i <;> rfl

def restore {n : ℕ} (U : Mat ℤ n n) (a d : Option (Vec ℤ n)) : IP.Answer n :=
  match a, d with
  | none, _ => .infeasible
  | some x, none => .optimal (U *ᵥ x)
  | some x, some y => .unbounded (U *ᵥ x) (U *ᵥ y)

theorem restoreCode {d : ∀ i, Option (Vec ℤ (n i))}
    (hU : SP E (fun i ↦ .integerMatrix (U i)))
    (ha : SP E (fun i ↦ vectorReply (a i))) (hd : SP E (fun i ↦ vectorReply (d i))) :
    SP E (fun i ↦ .ipAnswer (restore (U i) (a i) (d i))) := by
  obtain ⟨fa,hx⟩ := unpackCode hU.len ha
  obtain ⟨fd,hy⟩ := unpackCode hU.len hd
  have h := productCode hU hx
  have g := productCode hU hy
  have he := fd.holds.ite ((Run.yes E).both (h.both g)) ((Run.no E).both h)
  refine (fa.holds.ite ((Run.yes E).both he) ((Run.no E).both (Run.no E))).congr fun i ↦ ?_
  cases a i <;> cases d i <;> rfl

end GroupOptimization.TrimodularIP.Short.Translation

import TrimodularIP.SearchCode.Box
import TrimodularChallenges.UnitProgram

/-! # Constructing the outer LP from the encoded unit-box instance -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Margin GroupSFM.Machine
open scoped Classical

namespace Margin.Code
variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}

theorem minusVector {x : ∀ u, Query (n u)} (h : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (-(x u))) :=
  h.len.vector fun _ l hi ↦ ((h.pull l).entry hi).negQ

theorem minusRows {M : ∀ u, Fin (m u) → Query (n u)}
    (h : SP E (fun u ↦ .mat (Matrix.of (M u)))) :
    SP E (fun u ↦ .mat (Matrix.of (fun i ↦ -M u i))) :=
  h.len.vec fun _ l hi ↦ minusVector ((h.pull l).line hi)

theorem consRow {M : ∀ u, Fin (m u) → Query (n u)} {x : ∀ u, Query (n u)}
    (h : SP E (fun u ↦ .rats (x u))) (a : SP E (fun u ↦ .mat (Matrix.of (M u)))) :
    SP E (fun u ↦ .mat (Matrix.of (Fin.cons (x u) (M u)))) := by
  refine (a.prepend h).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  change Fin.cons (α := fun _ ↦ Value) (Value.rats (x u)) (fun j ↦ Value.rats (M u j)) i =
    Value.rats (Fin.cons (α := fun _ ↦ Query (n u)) (x u) (M u) i)
  cases i using Fin.cases <;> simp

end Margin.Code

namespace UnitBox
open Margin.Code

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ u, UnitBox (Fin (m u)) (n u)} {w : ∀ u, Fin (n u) → ℤ} {t : Ω → ℤ}

theorem unitRowsCode (hm : SP E (fun u ↦ .idx (m u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (Matrix.of (fun i : Fin (m u) ↦ unitRow (n u) i))) := by
  refine hm.vec fun D l hi ↦ ?_
  exact appendQ (singleQ (hm.pull l) hi (Run.oneQ D)) (zeroVector (hn.pull l))

theorem slackEqCode (h : SP E (fun u ↦ .integerMatrix (X u).Q)) :
    SP E (fun u ↦ .mat (Matrix.of (X u).slackEq)) := by
  refine h.len.vec fun D l hi ↦ ?_
  exact appendQ (singleQ (h.len.pull l) hi (Run.oneQ D)) (minusVector ((h.pull l).line hi))

theorem boxMatrixCode (h : SP E (fun u ↦ (X u).encoded (w u))) :
    SP E (fun u ↦ .mat ((X u).boxLP (w u) (t u)).A) := by
  have b := unitRowsCode h.fst.len h.snd.snd.snd.len
  have c := slackEqCode (X := X) h.fst
  refine (consRow (appendQ (zeroVector h.fst.len) (minusVector h.snd.snd.snd))
    (stackQ (stackQ (minusRows b) b) (stackQ c (minusRows c)))).congr fun u ↦ ?_
  exact congrArg Value.mat ((X u).boxLP_mat (w u) (t u)).symm

theorem boxRhsCode (h : SP E (fun u ↦ (X u).encoded (w u)))
    (ht : SP E (fun u ↦ .rat (t u))) :
    SP E (fun u ↦ .rats ((X u).boxLP (w u) (t u)).b) := by
  have mask := h.snd.snd.fst
  have hi : SP E (fun u ↦ .rats (fun i : Fin (m u) ↦ if i ∈ (X u).fixed then 0 else 1)) := by
    refine mask.len.vector fun D l hj ↦ ?_
    exact ((mask.pull l).get (i := fun i ↦ i.2) hj).iteQ (.zeroQ D) (.oneQ D)
  refine (ht.negQ.consQ (appendQ (appendQ (zeroVector h.fst.len) hi)
    (appendQ h.snd.fst (minusVector h.snd.fst)))).congr fun u ↦ ?_
  exact congrArg Value.rats ((X u).boxLP_rhs (w u) (t u)).symm

theorem boxCode (h : SP E (fun u ↦ (X u).encoded (w u)))
    (ht : SP E (fun u ↦ .rat (t u))) :
    SP E (fun u ↦ ((X u).boxLP (w u) (t u)).encode) := by
  refine (h.fst.len.add h.snd.snd.snd.len).both
    ((boxMatrixCode (t := t) h).both ((boxRhsCode h ht).both (Q := fun _ _ ↦ True) ?_))
  refine h.fst.len.vec fun _ _ hi ↦ ?_
  exact hi.congr fun i ↦ by
    have e := congrFun ((X i.1).boxLP_coord (w i.1) (t i.1)) i.2
    exact congrArg (fun j : Fin (m i.1 + n i.1) ↦ Value.idx j.val) e.symm

end UnitBox
end GroupOptimization.TrimodularIP

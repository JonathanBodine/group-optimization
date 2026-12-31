import GeneralDeltaIP.TrioPath.Code

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

open GroupSFM GroupSFM.Machine

theorem pathList : PathList := by
  intro Ω E n t A size data legal
  choose p valid eq using fun i j ↦ PathProof.place (legal i j)
  refine ⟨p,?_,valid⟩
  have src : SP E (fun i ↦ .mat (overQ (A i)ᵀ)) := data
  refine size.vec fun F l key ↦ ?_
  let B (w : Steps n) := rows (A w.1) w.2
  have trio : SP F (fun w ↦ .integerMatrix (B w)) := by
    change SP F (fun w ↦ .mat (overQ (B w)))
    refine (Run.const F 3).vec fun _ h j ↦ (src.len.pull (h.trans l)).vector fun G e v ↦ ?_
    have x := (src.pull ((e.trans h).trans l)).line v
    exact x.entry ((Run.const G 3).packIndex (key.pull (e.trans h)) (j.pull e))
  exact (PathProof.posCode trio).congr fun i ↦ congrArg Value.integerMatrix (eq i.1 i.2).symm

theorem pathMatrix_none {p : Path t} {i : Fin 3} :
    p i = none ↔ pathMatrix p i = 0 := by
  change p i = none ↔ pin (p i) = 0
  cases p i with
  | none => simp [pin]
  | some l =>
    have ne : pin (some l) ≠ 0 := by
      intro e
      have h := congrFun e l.1
      simp [pin,unit,Stable.Box.act] at h
      split at h <;> contradiction
    simp [ne]

theorem pathMatrix_some {p : Path t} {i : Fin 3} {v : Fin t} {s : Bool} :
    p i = some (v,s) ↔ pathMatrix p i v = Stable.Box.act s 1 := by
  change p i = some (v,s) ↔ pin (p i) v = _
  cases p i with
  | none => cases s <;> simp [pin,Stable.Box.act]
  | some l =>
    rcases l with ⟨u,d⟩
    by_cases h : u = v
    · subst u
      cases s <;> cases d <;> simp [pin,unit,Stable.Box.act]
    cases s <;> simp [pin,unit,h,Ne.symm h,Stable.Box.act]

theorem Placed.physical {p : Path t} (ok : Placed B p) {i j : Fin 3}
    {v w : Fin t} {a b : Bool} (x : p i = some (v,a)) (y : p j = some (w,b)) (ne : v ≠ w) :
    ∃ k, unit (v,a) - unit (w,b) = B k ∨ unit (v,a) - unit (w,b) = - B k := by
  have ij : i ≠ j := by
    rintro rfl
    exact ne (congrArg Prod.fst (Option.some.inj (x.symm.trans y)))
  simpa only [x,y,pin] using ok.edge i j ij

end GroupOptimization.GeneralDeltaIP.Terminals

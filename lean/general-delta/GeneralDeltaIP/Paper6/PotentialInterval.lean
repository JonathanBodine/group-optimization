import GeneralDeltaIP.Paper6.PotentialSite

/-! # Uniform compilation of tension intervals, signs, and their prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WalkLP

variable {Ω : Type} {E : Env Ω} {n K : Ω → ℕ}

theorem branchZ {x y : Ω → ℤ} {p : Ω → Prop} [DecidablePred p]
    (test : SP E (fun i ↦ .bit (decide (p i)))) (a : SP E (fun i ↦ .rat (x i)))
    (b : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .rat ((if p i then x i else y i) : ℤ)) :=
  (test.ite a b).congr fun i ↦ by split <;> rfl

theorem twice {K : Ω → ℕ} (cap : SP E (fun i ↦ .rat (K i))) :
    SP E (fun i ↦ .rat ((2 * (K i:ℤ)) : ℤ)) :=
  (cap.addQ cap).congr fun _ ↦ by simp [two_mul]

theorem negZ {x : Ω → ℤ} (u : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .rat ((-x i) : ℤ)) := u.negQ.congr fun _ ↦ by simp

theorem capZ {K : Ω → ℕ} (cap : SP E (fun i ↦ .rat (K i))) :
    SP E (fun i ↦ .rat (K i:ℤ)) := cap.congr fun _ ↦ by simp

theorem zeroZ (E : Env Ω) : SP E (fun _ ↦ .rat (0:ℤ)) :=
  (Run.const E 0).castQ.congr fun _ ↦ by simp

namespace Tube

variable {a : ∀ i, Tube (n i)} {u v : ∀ i, Literal (Fin (n i))}

def input {n : ℕ} (t : Tube n) := Value.pair (.idx t.u.val)
  (.pair (site t.v) (.pair (.rat t.l) (.pair (.rat t.h) (.rat t.c))))

theorem unaryCode (size : SP E (fun i ↦ .idx (n i))) (cap : SP E (fun i ↦ .rat (K i)))
    (t : SP E (fun i ↦ (a i).input)) (i : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (((a i).row (K i)).unary (u i))) := by
  have none := equalSite t.snd.fst (noneSite E n)
  have up := (equalLit size i (nodeKey t.fst false)).conj none
  have lo := (equalLit size i (nodeKey t.fst true)).conj none
  exact branchZ up t.snd.snd.snd.fst (branchZ lo (negZ t.snd.snd.fst) (capZ cap))

theorem pairCode (size : SP E (fun i ↦ .idx (n i))) (cap : SP E (fun i ↦ .rat (K i)))
    (t : SP E (fun i ↦ (a i).input)) (i : SP E (fun i ↦ (states (n i)).key (u i)))
    (j : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .rat (((a i).row (K i)).pair (u i) (v i))) := by
  have up := (equalLit size i (nodeKey t.fst false)).conj (equalSite t.snd.fst (litSite size j))
  have lo := (equalLit size i (nodeKey t.fst true)).conj (equalSite t.snd.fst (flippedSite size j))
  exact branchZ up t.snd.snd.snd.fst (branchZ lo (negZ t.snd.snd.fst) (twice cap))

theorem rowCode (size : SP E (fun i ↦ .idx (n i))) (cap : SP E (fun i ↦ .rat (K i)))
    (t : SP E (fun i ↦ (a i).input)) :
    SP E (fun i ↦ ((a i).row (K i)).input) := by
  have count := statesCount size
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine count.vector fun D l j ↦ ?_
    have i := atKey (E := D) (fun i ↦ states (n i.1)) j
    exact unaryCode (size.pull l) (cap.pull l) (t.pull l) i
  · refine count.vec fun D l j ↦ (count.pull l).vec fun F r k ↦ ?_
    have i := atKey (E := D) (fun i ↦ states (n i.1)) j
    have z := atKey (E := F) (fun i ↦ states (n i.1.1)) k
    exact pairCode (size.pull (r.trans l)) (cap.pull (r.trans l)) (t.pull (r.trans l)) (i.pull r) z
  refine size.vector fun D l j ↦ ?_
  have head := t.snd.fst.pull l
  have c := t.snd.snd.snd.snd.pull l
  have lo := branchZ (equalSite head (litSite (size.pull l) (nodeKey j false))) c (zeroZ D)
  have hi := branchZ (equalSite head (litSite (size.pull l) (nodeKey j true))) c (zeroZ D)
  have src := branchZ (j.eqFin (t.fst.pull l)) c (zeroZ D)
  exact (src.subQ (hi.subQ lo)).congr fun _ ↦ by simp only [row,Int.cast_sub]

end Tube

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

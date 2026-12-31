import GeneralDeltaIP.BoxClauseCode.Basic

/-! # Reading signed bounds and testing forbidden pairs -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box.RoundCode

open GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} {t : ∀ i, Fin (n i) → ℤ}
    {u v : ∀ i, Literal (Fin (n i))}

theorem boundCode (arg : SP E (fun i ↦ data (C i)))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .rat ((C i).bound (u i) (v i))) := by
  let R := fun i ↦ WalkLP.states (n i)
  have row := arg.snd.snd.get (i := fun i ↦ (R i).e.symm (u i)) p
  refine (row.get (i := fun i ↦ (R i).e.symm (v i)) q).congr fun i ↦ ?_
  change Value.rat ((C i).bound ((R i).e ((R i).e.symm (u i)))
    ((R i).e ((R i).e.symm (v i)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem edgeCode (size : SP E (fun i ↦ .idx (n i))) (arg : SP E (fun i ↦ data (C i)))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (edge (C i) (u i) (v i)))) := by
  have dif := ((WalkLP.nodeParts size p).1.eqFin (WalkLP.nodeParts size q).1).neg
  have lim := (Run.const E 2).castQ.mulQ arg.fst.castQ
  exact (dif.conj ((boundCode arg p q).ltQ lim)).iff fun _ ↦ by
    unfold edge
    norm_cast

theorem badCode (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (bad (C i) (t i) (u i) (v i)))) := by
  have sum := (highCode floors p).addQ (highCode floors q)
  exact ((edgeCode floors.len arg p q).conj ((boundCode arg p q).ltQ sum)).iff fun _ ↦ by
    unfold bad
    norm_cast

theorem graphCode (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦ (WalkLP.states (n i)).graph (rounding (C i) (t i)).relation) := by
  have count := WalkLP.statesCount floors.len
  refine count.vec fun D l j ↦ (count.pull l).vec fun F k m ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ WalkLP.states (n i.1)) j
  have q := WalkLP.atKey (E := F) (fun i ↦ WalkLP.states (n i.1.1)) m
  exact badCode ((arg.pull l).pull k) ((floors.pull l).pull k) (p.pull k) q

end GroupOptimization.GeneralDeltaIP.Stable.Box.RoundCode

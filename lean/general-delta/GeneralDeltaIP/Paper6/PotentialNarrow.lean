import GeneralDeltaIP.Paper6.PotentialLP

/-! # Clamping the translated literal and signed-pair bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WalkLP

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {z : ∀ i, Fin (n i) → ℤ}
    {C : ∀ i, Stable.Box.System (Fin (n i))} {u v : ∀ i, Literal (Fin (n i))}

theorem clampCode {x : Ω → ℤ} (cap : SP E (fun i ↦ .idx (k i)))
    (h : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .rat (clamp (k i) (x i))) := by
  have q := cap.castQ
  exact ((q.negQ.subQ (.oneQ E)).maxQ (q.minQ h)).congr fun _ ↦ by simp [clamp]

theorem literalCode (h : SP E (fun i ↦ .integerVector (z i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (atLit (z i) (u i) : ℤ)) := by
  obtain ⟨j,b⟩ := nodeParts h.len p
  have a := h.entry j
  exact ((RoundCode.flag b).ite a a.negQ).congr fun i ↦ by
    cases e : (u i).2 <;> simp [atLit,act,e]

theorem narrowBound (cap : SP E (fun i ↦ .idx (k i)))
    (arg : SP E (fun i ↦ raw (C i))) (h : SP E (fun i ↦ .integerVector (z i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .rat ((narrow (k i) (C i) (z i)).bound (u i) (v i))) := by
  have b : SP E (fun i ↦ .rat ((C i).bound (u i) (v i))) := by
    have row := arg.snd.snd.get (i := fun i ↦ (states (n i)).e.symm (u i)) p
    refine (row.get (i := fun i ↦ (states (n i)).e.symm (v i)) q).congr fun i ↦ ?_
    change Value.rat ((C i).bound ((states (n i)).e ((states (n i)).e.symm (u i)))
      ((states (n i)).e ((states (n i)).e.symm (v i)))) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have diff := ((nodeParts h.len p).1.eqFin (nodeParts h.len q).1).neg
  have active := diff.conj (b.ltQ ((Run.const E 2).castQ.mulQ arg.fst))
  have on := active.iff (B := fun i ↦ edge (C i) (u i) (v i)) fun _ ↦ by
    unfold edge
    norm_cast
  have val : SP E (fun i ↦ .rat ((C i).bound (u i) (v i) -
      (atLit (z i) (u i) + atLit (z i) (v i)) : ℤ)) :=
    (b.subQ ((literalCode h p).addQ (literalCode h q))).congr fun _ ↦ by simp
  have lim := (Run.const E 2).mul cap
  exact (on.ite (clampCode lim val) lim.castQ).congr fun i ↦ by
    by_cases e : edge (C i) (u i) (v i) <;> simp [narrow,e]

theorem narrowCode (cap : SP E (fun i ↦ .idx (k i)))
    (arg : SP E (fun i ↦ raw (C i))) (h : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ data (narrow (k i) (C i) (z i))) := by
  have count := statesCount h.len
  refine cap.both (Q := fun _ _ ↦ True)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine count.vector fun D l j ↦ ?_
    have p := atKey (E := D) (fun i ↦ states (n i.1)) j
    have val := ((arg.snd.fst.pull l).entry j).subQ (literalCode (h.pull l) p)
    refine clampCode (E := D) (k := fun i ↦ k i.1) (x := fun i ↦ (C i.1).upper ((states (n i.1)).e i.2) -
      atLit (z i.1) ((states (n i.1)).e i.2)) (cap.pull l) ?_
    exact val.congr fun _ ↦ by simp [states,vertices]; rfl
  refine count.vec fun D l j ↦ (count.pull l).vec fun F k m ↦ ?_
  have p := atKey (E := D) (fun i ↦ states (n i.1)) j
  have q := atKey (E := F) (fun i ↦ states (n i.1.1)) m
  exact narrowBound (cap.pull (k.trans l)) (arg.pull (k.trans l)) (h.pull (k.trans l)) (p.pull k) q

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

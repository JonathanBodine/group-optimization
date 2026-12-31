import GeneralDeltaIP.BoxLP.Model
import GeneralDeltaIP.WalkCode.Matrix

/-! # Encoding box inequalities in literal-pair order -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box.BoxLP

open Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open WalkLP (states statesCount nodeParts atKey)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
  {u v : ∀ i, Literal (Fin (n i))} {k : ∀ i, Fin (n i)}
  {C : ∀ i, System (Fin (n i))} {d : ∀ i, Literal (Fin (n i)) → ℤ}

private theorem coeffCode (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (j : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (coeff (u i) (k i))) := by
  obtain ⟨x,b⟩ := nodeParts h p
  have sign := (b.eqFin (WalkLP.side true)).iff (B := fun i ↦ (u i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have one := Run.oneQ E
  refine ((x.eqFin j).ite (sign.ite one one.negQ) (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases eq : (u i).1 = k i <;> cases s : (u i).2 <;> simp [coeff, eq, act, s]

private theorem rowCode (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .integerVector (entry (u i) (v i))) := by
  have same := (nodeParts h p).1.eqFin (nodeParts h q).1
  refine h.vector fun _ l j ↦ ?_
  have a := coeffCode (h.pull l) (p.pull l) j
  have b := coeffCode (h.pull l) (q.pull l) j
  refine ((same.pull l).ite (a.addQ a) (a.addQ b)).congr fun i ↦ ?_
  by_cases eq : (u i.1).1 = (v i.1).1 <;> simp [entry,eq]

theorem matrixCode (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (rows (n i)).table fun p ↦ .integerVector (entry p.1 p.2)) := by
  let L := fun i ↦ states (n i)
  have len := statesCount h
  refine NumberLP.prodTable L L (fun _ p ↦ .integerVector (entry p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have key := atKey (E := F) (fun i ↦ L i.1) a
  exact rowCode (h.pull (r.trans l)) (key.pull r) (atKey (E := U) (fun i ↦ L i.1.1) b)

theorem boundsCode (h : SP E (fun i ↦ .idx (n i)))
    (info : SP E (fun i ↦ data (C i)))
    (lim : SP E (fun i ↦ (states (n i)).weights (d i))) :
    SP E (fun i ↦ (rows (n i)).weights fun p ↦ rhs (C i) (d i) p.1 p.2) := by
  let L := fun i ↦ states (n i)
  have len := statesCount h
  refine NumberLP.prodTable L L (fun i p ↦ .rat (rhs (C i) (d i) p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have p := atKey (E := F) (fun i ↦ L i.1) a
  have q := atKey (E := U) (fun i ↦ L i.1.1) b
  have same := ((nodeParts (h.pull l) p).1.pull r).eqFin (nodeParts (h.pull (r.trans l)) q).1
  have up := (info.snd.fst.pull l).entry a
  have aux := (lim.pull l).entry a
  have pair := (((info.snd.snd.pull l).get (i := fun i ↦ i.2) a).pull r).entry b
  refine (same.ite (((up.addQ up).minQ aux).pull r) pair).congr fun i ↦ ?_
  by_cases eq : ((L i.1.1).e i.1.2).1 = ((L i.1.1).e i.2).1 <;>
    simp [rhs, L, states, WalkLP.vertices] at eq ⊢ <;> simp [eq,two_mul] <;> rfl

end GroupOptimization.GeneralDeltaIP.Stable.Box.BoxLP

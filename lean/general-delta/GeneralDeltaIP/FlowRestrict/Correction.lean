import GeneralDeltaIP.FlowRestrict.Data
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

variable {n : Ω → ℕ} {π : ∀ i, Fin (n i) → G} {σ : Ω → G} {v : ∀ i, Fin (n i) → ℤ}

theorem evalCode (hs : ∀ i, E.oracle i = silent)
    (sign : SP E (fun i ↦ .labels e (π i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (∑ j, v i j • π i j)) := by
  let L : ∀ i, Labelling.{0} (n i) := fun i ↦ ⟨g,G,inferInstance,e,π i,0⟩
  have table : SP E (fun _ ↦ .fixedTable e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have h : SP E (fun i ↦ (L i).input) := table.both (sign.both (Run.const E (e.symm 0).val))
  exact Run.evaluateZ (L := L) (x := v) h word hs

theorem halfCode (hs : ∀ i, E.oracle i = silent)
    (sign : SP E (fun i ↦ .groupIndex e (σ i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (((∑ j, v i j) / 2 : ℤ) • σ i)) := by
  have sum : SP E (fun i ↦ .heights fun _ : Fin 1 ↦ ∑ j, v i j) :=
    Run.fixedVector fun _ ↦ word.sumQArray.congr fun _ ↦ by simp
  have two : SP E (fun _ ↦ .heights fun _ : Fin 1 ↦ (2 : ℤ)) :=
    Run.fixedVector fun _ ↦ (Run.const E 2).castQ.congr fun _ ↦ by simp
  have u : SP E (fun i ↦ .labels e (fun _ : Fin 1 ↦ σ i)) :=
    Run.fixedVector fun _ ↦ sign
  refine (sum.divArrayPass two hs (by intros; norm_num)).share hs fun _ l a ↦ ?_
  exact (evalCode (v := fun i (_ : Fin 1) ↦ (∑ j, v i j) / 2)
    (l.silent hs) (u.pull l) a.fst).congr fun _ ↦ by simp

theorem corrCode (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ .labels e (π i))) (b : SP E (fun i ↦ .groupIndex e (σ i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (correction (π i) (σ i) (v i))) := by
  refine (evalCode hs a word).share hs fun _ l f ↦ ?_
  refine (halfCode (l.silent hs) (b.pull l) (word.pull l)).share (l.silent hs) fun _ k h ↦ ?_
  exact (groupMap₂ e (fun x y ↦ -x+y) (f.pull k) h).integer (k.silent (l.silent hs))

theorem residualCode {a : Ω → G} {d : ∀ i, Fin (K i).n → ℤ}
    (hs : ∀ i, E.oracle i = silent) (h : SP E (fun i ↦ (C i).data e))
    (goal : SP E (fun i ↦ .groupIndex e (a i))) (word : SP E (fun i ↦ .integerVector (d i))) :
    ISP E (fun i ↦ .groupIndex e (a i - correction (C i).π (C i).σ (d i))) := by
  refine (corrCode hs h.snd.snd.fst h.snd.snd.snd.fst word).share hs fun _ l corr ↦ ?_
  exact (groupMap₂ e (· - ·) (goal.pull l) corr).integer (l.silent hs)

theorem labelCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (x i).val)) :
    ISP E (fun i ↦ .groupIndex e (label (C i) (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have y := (row.get (i := x) b).snd.fst
  have z := (row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)).snd.fst
  exact residualCode hs h (groupMap₂ e (· - ·) y z) (contribCode (x := x) data a b)

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables

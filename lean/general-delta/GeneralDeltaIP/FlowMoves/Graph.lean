import GeneralDeltaIP.FlowMoves.Tables

/-! # The doubled incidence matrix and the final balance test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}
open Stable NumberLP

variable {d : ∀ i, Fin (n i) → ℤ}

private theorem linkCode {u : ∀ i, Fin (n i)} (hd : SP E (fun i ↦ .integerVector (d i)))
    (key : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ (vertices (n i)).table fun j ↦ .rat ((link (d i) (u i)).val j)) := by
  have a := (hd.entry key).ltQ (Run.zeroQ E)
  have v : SP E (fun i ↦ .rat (sign (d i (u i)))) := by
    refine (a.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ ?_
    by_cases h : d i (u i) < 0
    · have ht : (d i (u i) : ℚ) < 0 := by exact_mod_cast h
      simp [ht,sign,h]
    have ht : ¬ (d i (u i) : ℚ) < 0 := by exact_mod_cast h
    simp [ht,sign,h]
  have row : SP E (fun i ↦ .vec (n i) fun j ↦
      .rat ((if j = u i then sign (d i (u i)) else 0 : ℤ))) := by
    refine hd.len.vec fun D l j ↦ ?_
    refine ((j.eqFin (key.pull l)).ite (v.pull l) (Run.zeroQ D)).congr fun i ↦ ?_
    by_cases h : i.2 = u i.1 <;> simp [h]
  refine vertexTable _ ?_ ?_
  · simpa only [link_left] using row
  simpa only [link_right] using row

private theorem rawCode (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) :
    SP E (fun i ↦ (edges (n i) (m i)).table fun e ↦ (vertices (n i)).table
      fun j ↦ .rat (Values (double (f i) (d i)) e j)) := by
  refine edgeTable _ g.snd.len ?_ ?_ ?_
  · refine g.snd.len.vec fun _ l k ↦ vertexTable _ ?_ ?_
    · have row := (g.snd.pull l).line (i := fun i ↦ i.2) k
      simpa only [Values,double,embed_val,Value.integerVector,Value.rats,of_apply] using row
    exact (g.fst.pull l).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦
      by simp [double,Values,Dart.val,atom,embed]
  · refine g.snd.len.vec fun _ l k ↦ vertexTable _ ?_ ?_
    · exact (g.fst.pull l).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦
        by simp [double,Values,Dart.val,atom,embed]
    have row := (g.snd.pull l).line (i := fun i ↦ i.2) k
    simpa only [Values,double,embed_val,Value.integerVector,Value.rats,of_apply] using row
  refine hd.len.vec fun _ l k ↦ (g.snd.len.pull l).vec fun _ r _ ↦ ?_
  exact (linkCode (hd.pull l) k).pull r

theorem graphCodeDouble (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) :
    SP E (fun i ↦ graphCode (graph (f i) (d i))) := by
  have mat : SP E (fun i ↦ .integerMatrix (Matrix.of (Values (graph (f i) (d i))))) := by
    simpa only [Value.integerMatrix,Value.integerVector,Value.rats,Numbering.table,
      of_apply,graph_value] using rawCode g hd
  exact (g.fst.add g.fst).both mat

theorem checkCode (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide (flux (f i) (x i) = d i))) := by
  refine (hd.len.all (R := fun i j ↦ flux (f i) (x i) j = d i j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  intro D l j
  have arr : SP D (fun i : Steps n ↦ .rats (fun k ↦
      (x i.1 k : ℚ) * Values (f i.1) k i.2)) := by
    refine (hx.len.pull l).vector fun _ r k ↦ ?_
    have row := (g.snd.pull (r.trans l)).line (i := fun i ↦ i.2) k
    have a := row.entry (j := fun i : Steps (fun i : Steps n ↦ m i.1) ↦ i.1.2) (j.pull r)
    exact ((hx.pull (r.trans l)).entry k).mulQ a
  refine (arr.sumQArray.eqQ ((hd.pull l).entry j)).iff fun i ↦ ?_
  rw [flux_apply]
  norm_cast

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

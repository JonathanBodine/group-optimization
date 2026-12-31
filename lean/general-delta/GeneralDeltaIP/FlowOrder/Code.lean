import GeneralDeltaIP.FlowOrder.Enumerate

/-! # Computing all masks, potential gains and round-trip tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP NetworkOpt
open private coverByPairsOfBalls_aux_dist coverByPairsOfBalls_aux_distRun
  coverByPairsOfBalls_aux_attain coverByPairsOfBalls_aux_shorten coverByPairsOfBalls_aux_le
  partitionSubroutine_aux_forget cellSubroutine_aux_tag cellSubroutine_aux_route
  cellSubroutine_aux_tagRun residualProblem_aux_group from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

def make {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w) (k : ℕ) : Plan n G where
  count := (Menu.formulas (metric D w h) k).len
  state := (Menu.formulas (metric D w h) k).get
  close := near (metric D w h)
  tag := gain D w

variable {Ω : Type} {E : Env Ω} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℚ}

theorem encode (k : ℕ) (h : ∀ i, 0 ≤ w i)
    (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : SP E (fun i ↦ (L i).input)) (hw : SP E (fun i ↦ .rats (w i))) :
    SP E (fun i ↦ (make (Tolls.network (tail i) (head i) (L i)) (w i) (h i) k).input
      (L i).e) := by
  let D := fun i ↦ Tolls.network (tail i) (head i) (L i)
  let d := fun i ↦ metric (D i) (w i) (h i)
  have g := residualProblem_aux_group (g := fun i ↦ (L i).e) hl.fst
  have arcs : SP E (fun i ↦ .vec (e i) fun j ↦ .endpoints ((D i).tail j,(D i).head j)) :=
    ht.len.vec fun _ l j ↦ ((ht.pull l).get (i := fun i ↦ i.2) j).both
      ((hh.pull l).get (i := fun i ↦ i.2) j)
  have data : SP E (fun i ↦ Menu.distances (d i)) := by
    refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
    have dst := coverByPairsOfBalls_aux_distRun
      (D := fun i : Steps (fun i : Steps n ↦ n i.1) ↦ partitionSubroutine_aux_forget (D i.1.1))
      (v := fun i ↦ i.2) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
      (hw.pull (r.trans l)) (fun i ↦ h _) v
    exact dst.entry (j := fun i ↦ i.1.2) (u.pull r)
  have labels : SP E (fun i ↦ .vec (n i) fun j ↦ .labels (L i).e (gain (D i) (w i) j)) := by
    refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
    have tags := cellSubroutine_aux_tagRun
      (D := fun i : Steps (fun i : Steps n ↦ n i.1) ↦ D i.1.1)
      (v := fun i ↦ i.2) (g := fun i ↦ (L i.1.1).e)
      (g.pull (r.trans l)) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
      (hl.snd.fst.pull (r.trans l)) (hw.pull (r.trans l)) (fun i ↦ h _) v
    exact tags.get (i := fun i ↦ i.1.2) (u.pull r)
  exact (Menu.formulasCode k data).both ((Menu.nearCode data).both labels)

end GroupOptimization.GeneralDeltaIP.Flow.Orders

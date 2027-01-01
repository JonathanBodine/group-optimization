import GeneralDeltaIP.AstraWalks.CellCode
import GeneralDeltaIP.AstraWalks.ScaledBalls
import GeneralDeltaIP.AstraWalks.PrivateChains
import GeneralDeltaIP.Paper6.OrderSolve

/-! # The exact private-chain diagram in strongly polynomial time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

open Flow.Orders
variable {D : GainMultidigraph (Fin n) (Fin e) PUnit} {w : Fin e → ℚ}
    {d : Space n} {A : Mask n}

open Certificates NetworkOpt TrimodularIP.Program
open private coverByPairsOfBalls_aux_distRun partitionSubroutine_aux_forget
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

theorem short {r : ℚ} (l : r < 1) (h : 0 ≤ w) (x y : Fin n) :
    (metric D w h).dist x y ≤ r ↔ Within D w x y r := by
  constructor
  · intro p
    obtain ⟨q,u,v,t,_⟩ := route D w h x y (p.trans_lt l)
    exact ⟨_,u ▸ v ▸ q.follows,t.trans p⟩
  exact fun ⟨_,u,v⟩ ↦ (distance_le D w h _ _ u).trans v

def diagram (K : ℕ) (D : GainMultidigraph (Fin n) (Fin e) PUnit)
    (w : Fin e → ℚ) (h : 0 ≤ w) : Diagram n :=
  ⟨stages (allDisks (normal D w h)) K,near (metric D w h)⟩

theorem accurate (h : 0 ≤ w) : (diagram K D w h).Accurate D w K := by
  have p (A) : (diagram K D w h).Main A ↔ Form (Basic D w) K A :=
    enumerated (fun _ ↦ all_basic h)
  refine ⟨p,fun x y ↦ ?_,(p _).mpr ?_,(p _).mpr ?_,
    fun _ _ _ _ ↦ Diagram.correct (fun v ↦ ?_)⟩
  · simp only [diagram,near,mem_filter,mem_univ,true_and,short (by norm_num : (1:ℚ)/4 < 1) h]
  · exact ⟨∅,by simp,by simp,by simp [Depends]⟩
  · exact ⟨∅,by simp,by simp,by simp [Depends]⟩
  simp [diagram,near,(metric D w h).self]

namespace Build

variable {Ω : Type} {E : Env Ω} {n e : Ω → ℕ}
    {u v : ∀ i, Fin (e i) → Fin (n i)} {w : ∀ i, Fin (e i) → ℚ} {d : ∀ i, Space (n i)}

theorem balls (b : Bool) (a : SP E (fun i ↦ Menu.distances (d i))) :
    SP E (fun i ↦ table (disks (d i) b)) := by
  have p := a.len.finRange.product a.len.finRange
  refine p.listMap (B := fun i ↦ Mask (n i)) (d := fun _ ↦ Value.mask)
    (f := fun i ↦ disk (d i) b) ?_
  intro F l x
  have z := Menu.dir b (a.pull l) x.fst x.snd
  have r := (z.ltQ (Run.oneQ F)).iteQ z (Run.zeroQ F)
  refine (a.len.pull l).mask fun H t j ↦ ?_
  exact ((Menu.dir b (a.pull (t.trans l)) (x.fst.pull t) j).leQ (r.pull t)).iff
    fun _ ↦ by simp [disk,ball,side]

theorem weights (h : ∀ i, 0 ≤ w i) (a : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ .rats (w i))) : SP E (fun i ↦ .rats (scaled (n i) (w i))) := by
  have s := p.len.sumQ (x := w) fun _ l j ↦ (p.pull l).entry (j := fun i ↦ i.2) j
  have r := (Run.oneQ E).addQ (a.castQ.mulQ s)
  refine p.len.vector fun D l j ↦ ?_
  have t := (p.pull l).entry (j := fun i ↦ i.2) j
  exact t.divQ (r.pull l) (fun i ↦ (pos (n := n i.1) (h i.1)).ne')

theorem distances (h : ∀ i, 0 ≤ w i)
    (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (u i j).val))
    (hh : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (v i j).val))
    (hw : SP E (fun i ↦ .rats (w i))) :
    SP E (fun i ↦ Menu.distances (metric
      (Flow.Tolls.network (u i) (v i) (labels (e i))) (w i) (h i))) := by
  let D := fun i ↦ Flow.Tolls.network (u i) (v i) (labels (e i))
  have arcs : SP E (fun i ↦ .vec (e i) fun j ↦ .endpoints ((D i).tail j,(D i).head j)) :=
    ht.len.vec fun _ l j ↦ ((ht.pull l).get (i := fun i ↦ i.2) j).both
      ((hh.pull l).get (i := fun i ↦ i.2) j)
  refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
  have dst := coverByPairsOfBalls_aux_distRun
    (D := fun i : Steps (fun i : Steps n ↦ n i.1) ↦ partitionSubroutine_aux_forget (D i.1.1))
    (v := fun i ↦ i.2) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
    (hw.pull (r.trans l)) (fun i ↦ h _) v
  exact dst.entry (j := fun i ↦ i.1.2) (u.pull r)

theorem compile (K : ℕ) (h : ∀ i, 0 ≤ w i)
    (a : SP E (fun i ↦ input (u i) (v i) (w i))) :
    SP E (fun i ↦ (diagram K (Flow.Tolls.network (u i) (v i) (labels (e i))) (w i) (h i)).code) := by
  have x := a.snd.fst
  have p := a.snd.snd.fst
  have q := a.snd.snd.snd.fst
  have t := a.snd.snd.snd.snd
  have d := distances (fun i ↦ valid (n i) (h i)) x p q (weights h x t)
  have b := (balls false d).append (balls true d)
  exact (stagesCode K x b).both (Menu.nearCode (distances h x p q t))

end Build

theorem exactDiagram : ExactDiagram := by
  intro C _
  let E := Certificates.make Job.size Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  have out := mapAct arg.fst arg fun _ a ↦
    Build.compile (u := Job.u) (v := Job.v) (w := Job.w) (complexity C) Job.h a
  let accept (i : Job) y := ∃ P : Diagram i.n, y = P.code ∧
    P.Accurate (Flow.Tolls.network i.u i.v (labels i.e)) i.w (complexity C)
  obtain ⟨q,a,b,run⟩ := Act.finish (N := Job.size) (src := Job.src) (h := Job.words)
    (accept := accept) out (fun i ↦ ⟨_,rfl,accurate i.h⟩)
  exact ⟨q,a,b,fun {n e} u v w h ↦ run ⟨n,e,u,v,w,h⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

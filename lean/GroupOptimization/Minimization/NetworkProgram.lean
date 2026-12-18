import GroupOptimization.Minimization.OracleWidth
import GroupOptimization.Minimization.OraclePrograms
import GroupOptimization.Minimization.Enforcement

/-!
# Computing ordinary rational directed cuts

All capacities are displayed rational registers. A minimum cut is computed
by specializing the rational cube solver to the capacity program. This
implementation requires no access to the individual numerators or denominators.
-/

namespace GroupOptimization.GroupSFM.Machine

open Cut

namespace Value

variable {n : ℕ}

def edge (a : Edge n) := pair (.arc a.1) (.rat a.2)

def weighted (W : Weighted n) := pair (.list edge W.arcs) (.rats W.weight)

def network (N : Network n) :=
  pair (.list edge N.arcs) (.pair (.pair (.rats N.source) (.rats N.sink)) (.rat N.direct))

end Value

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}
variable {a : ∀ u, Edge (n u)} {arcs : ∀ u, List (Edge (n u))}
variable {X P Q : ∀ u, Finset (Fin (n u))}
variable {N : ∀ u, Network (n u)} {W : ∀ u, Weighted (n u)}
variable {d : ∀ u, Presentation (Fin (n u))}

namespace Run

theorem sumListQ {xs : Ω → List ℚ} (h : SP E (fun u ↦ .list Value.rat (xs u))) :
    SP E (fun u ↦ .rat (xs u).sum) := by
  refine (h.sumQArray (x := fun u ↦ (xs u).get)).congr fun u ↦ ?_
  rw [← List.sum_ofFn, List.ofFn_get]

theorem edgePrice (ha : SP E (fun u ↦ .edge (a u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .rat (price (X u) (a u))) :=
  ((hx.mem ha.fst.fst).conj (hx.mem ha.fst.snd).neg).iteQ ha.snd (.zeroQ E)

theorem leaving (ha : SP E (fun u ↦ .list Value.edge (arcs u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .rat (Cut.leaving (arcs u) (X u))) :=
  (ha.listMap (B := fun _ ↦ ℚ) (f := fun u ↦ price (X u)) (d := fun _ ↦ Value.rat)
    fun _ l he ↦ he.edgePrice (hx.pull l)).sumListQ

theorem limit (hw : SP E (fun u ↦ .weighted (W u))) :
    SP E (fun u ↦ .rat (W u).limit) := by
  have ha := (hw.fst.listMap (B := fun _ ↦ ℚ) (f := fun _ ↦ Prod.snd)
    (d := fun _ ↦ Value.rat) fun _ _ he ↦ he.snd).sumListQ
  have hb := hw.snd.len.sumQ (x := fun u v ↦ |(W u).weight v|)
    fun _ l hi ↦ ((hw.snd.pull l).entry hi).absQ
  exact (ha.addQ hb).addQ (.oneQ E)

theorem network (hw : SP E (fun u ↦ .weighted (W u)))
    (hd : SP E (fun u ↦ .presentation (d u))) (hp : SP E (fun u ↦ .mask (P u)))
    (hq : SP E (fun u ↦ .mask (Q u))) (hm : SP E (fun u ↦ .rat (W u).limit)) :
    SP E (fun u ↦ .network ((W u).network (d u) (P u) (Q u))) := by
  have ha := hd.snd.snd.listMap (B := fun u ↦ Edge (n u)) (d := fun _ ↦ Value.edge)
    (f := fun u a ↦ (a, (W u).limit)) fun _ l he ↦ he.both (hm.pull l)
  have h1 := hd.snd.fst.fst.union hp
  have h2 := hd.snd.fst.snd.union hq
  have hb := hd.fst.holds.iteQ hm (.zeroQ E)
  refine (hw.fst.append ha).both ((both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_).both hb)
  · refine hp.len.vector fun D l hi ↦ ?_
    have h := ((hw.snd.pull l).entry hi).maxQ (.zeroQ D)
    exact h.addQ (((h1.pull l).mem hi).iteQ (hm.pull l) (.zeroQ D))
  · refine hq.len.vector fun D l hi ↦ ?_
    have h := ((hw.snd.pull l).entry hi).negQ.maxQ (.zeroQ D)
    exact h.addQ (((h2.pull l).mem hi).iteQ (hm.pull l) (.zeroQ D))

end Run

end GroupOptimization.GroupSFM.Machine

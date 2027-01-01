import GeneralDeltaIP.Paper6.PackingScanCode
import GeneralDeltaIP.Paper6.PackingCatalogue
import GeneralDeltaIP.PeelCode.Results
import GeneralDeltaIP.WalkCode.Traffic

/-! # Tabulating the edge and odd-cycle menu -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open WalkLP

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Stable.Graph (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {Z : ∀ i, WalkLP.Solution (Fin (n i))}

theorem blankCode (size : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ blank.encode (vertices (n i))) := by
  have m := statesCount size
  refine (Run.no E).both (Q := fun _ _ ↦ True) ?_
  refine m.vec fun F l u ↦ (m.pull l).vec fun H _ _ ↦ ?_
  exact (Run.no H).congr fun i ↦ by simp [blank]

theorem edgeCode {u v : ∀ i, Fin (n i)} (size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ .idx (u i).val)) (b : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ (edge (u i) (v i)).encode (vertices (n i))) := by
  have m := statesCount size
  refine (Run.no E).both (Q := fun _ _ ↦ True) ?_
  refine m.vec fun F l x ↦ (m.pull l).vec fun H r y ↦ ?_
  have h := ((x.pull r).eqFin ((nodeKey a false).pull (r.trans l))).conj
    (y.eqFin ((nodeKey b true).pull (r.trans l)))
  refine h.congr fun i ↦ ?_
  apply congrArg Value.bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,edge,states,mem_singleton,Prod.mk.injEq]
  exact decide_eq_true_iff.trans (and_congr (Equiv.eq_symm_apply _) (Equiv.eq_symm_apply _))

theorem cycleCode {z : ∀ i, Fin (n i)} {j : ∀ i, Fin (slotCount (n i))}
    (cert : ∀ i, (model (G i) univ (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits univ))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (root : SP E (fun i ↦ .idx (z i).val)) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (entry (G i) (Z i) (.inr (z i,j i))).encode (vertices (n i))) := by
  let a := fun i ↦ Peel.state (vertices (n i)) (z i) (amount (Z i) (z i))
    (traffic (G i) univ (Z i) (z i)) (j i)
  have input := routeData (G := G) (A := fun _ ↦ univ) (Z := Z) graph set data root
  have step := Peel.stateCode (j := fun i ↦ (j i).val) (Peel.residual thinRoute)
    (fun i ↦ (routed (G i) univ (w i) (Z i) (cert i)).1 (z i)) root input idx
  have route := Peel.pathCode (f := fun i ↦ (a i).2) root step.snd
  have path := extractCode (n := n)
    (D := fun i ↦ Peel.path (vertices (n i)) (z i) (a i).2) graph.len route
  have test := ((Run.zeroQ E).ltQ step.fst).iff (B := fun i ↦ 0 < (a i).1)
    (fun i ↦ by simp [a,vertices])
  refine (test.ite ((Run.yes E).both path) (blankCode (n := n) graph.len)).congr fun i ↦ ?_
  rw [entry]
  by_cases live : 0 < (a i).1
  · rw [ite_eq_left live,ite_eq_left live]; rfl
  rw [ite_eq_right live,ite_eq_right live]

def encoded {n m : ℕ} (T : Fin m → Item (Fin n)) :=
  Value.vec m fun j ↦ (T j).encode (vertices n)

theorem menuCode (cert : ∀ i, (model (G i) univ (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits univ))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y)) :
    SP E (fun i ↦ encoded (menu (G i) (Z i))) := by
  let L := fun i ↦ vertices (n i)
  let R := fun i ↦ vertices (slotCount (n i))
  let f := fun i k ↦ (entry (G i) (Z i) k).encode (L i)
  have size : SP E (fun i ↦ .idx (n i)) := graph.len
  refine NumberLP.sumTable (fun i ↦ (L i).prod (L i)) (fun i ↦ (L i).prod (R i)) f ?_ ?_
  · refine NumberLP.prodTable L L (fun i a ↦ f i (.inl a)) size ?_
    refine size.vec fun F l u ↦ (size.pull l).vec fun H r v ↦ ?_
    have test := (((graph.pull l).get (i := fun i ↦ i.2) u).pull r).get (i := fun i ↦ i.2) v
    have e := edgeCode (E := H) (n := fun i ↦ n i.1.1)
      (u := fun i ↦ i.1.2) (v := fun i ↦ i.2) (size.pull (r.trans l)) (u.pull r) v
    refine (test.ite e (blankCode (size.pull (r.trans l)))).congr fun i ↦ ?_
    change (if (G i.1.1).adj i.1.2 i.2 then _ else _) =
      (entry (G i.1.1) (Z i.1.1) (.inl (i.1.2,i.2))).encode (vertices (n i.1.1))
    rw [entry]
    split <;> rfl
  have m := (statesCount size).mul (statesCount size)
  refine NumberLP.prodTable L R (fun i a ↦ f i (.inr a)) m ?_
  refine size.vec fun F l u ↦ (m.pull l).vec fun H r v ↦ ?_
  exact cycleCode (E := H) (n := fun i ↦ n i.1.1)
    (G := fun i ↦ G i.1.1) (w := fun i ↦ w i.1.1) (Z := fun i ↦ Z i.1.1)
    (z := fun i ↦ i.1.2) (j := fun i ↦ i.2)
    (fun i ↦ cert i.1.1) (graph.pull (r.trans l)) (set.pull (r.trans l))
    (data.pull (r.trans l)) (u.pull r) v

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

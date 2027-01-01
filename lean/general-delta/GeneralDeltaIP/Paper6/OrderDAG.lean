import GeneralDeltaIP.Paper6.OrderTrace

/-! # Choosing a center inside each emitted piece

Use the doubled arc lengths in the state generator. Concatenation
through the generator's center then works from any vertex of a piece,
even when the generator's center itself has already been emitted. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


open NetworkOpt
open private translate from GeneralDeltaIP.FlowOrder.Results

variable {n e C : ℕ} {D : GainMultidigraph (Fin n) (Fin e) PUnit} {w : Fin e → ℚ}

def twice (w : Fin e → ℚ) := fun j ↦ 2 * w j

theorem nonneg (h : 0 ≤ w) : 0 ≤ twice w := fun i ↦ mul_nonneg (by norm_num) (h i)

theorem sum_twice (l : List (Fin e)) : (l.map (twice w)).sum = 2 * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,twice,mul_add]

theorem short_join {x u y : Fin n} (p q : Walk D)
    (ps : p.start = x) (pf : p.finish = u) (qs : q.start = u) (qf : q.finish = y)
    (a : (p.arcs.map (twice w)).sum ≤ 1/4) (b : (q.arcs.map (twice w)).sum ≤ 1/4) :
    ∃ r : Walk D, r.start = x ∧ r.finish = y ∧ (r.arcs.map w).sum ≤ 1/4 := by
  have left : Follows D x p.arcs u := ps ▸ pf ▸ p.follows
  have right : Follows D u q.arcs y := qs ▸ qf ▸ q.follows
  refine ⟨⟨x,y,p.arcs ++ q.arcs,(follows_append ..).mpr ⟨_,left,right⟩⟩,rfl,rfl,?_⟩
  rw [sum_twice] at a b
  simp only [List.map_append,List.sum_append]
  linarith

theorem piece {P : Plan n PUnit} (routes : P.Routed D (twice w))
    {A B} (edge : P.Edge A B) : quarter D w (A \ B) := by
  obtain ⟨u,nearby⟩ := edge.2.2.2
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr edge.2.2.1.2
  refine ⟨x,hx,?_⟩
  intro y hy
  obtain ⟨p,q,ps,pf,qs,qf,pl,ql,_⟩ := routes _ _ (nearby hx)
  obtain ⟨a,b,as',af,bs,bf,al,bl,_⟩ := routes _ _ (nearby hy)
  obtain ⟨i,si,fi,li⟩ := short_join q a qs qf as' af ql al
  obtain ⟨j,sj,fj,lj⟩ := short_join b p bs bf ps pf bl pl
  exact ⟨i,j,si,fi,sj,fj,li,lj⟩

theorem dag (D : GainMultidigraph (Fin n) (Fin e) PUnit) (pos : 1 ≤ C) (h : 0 ≤ w) :
    DAG (make D (twice w) (nonneg h) (formulas C)) D w C := by
  let d := metric D (twice w) (nonneg h)
  refine ⟨⟨Menu.has_form (d := d) (k := formulas C) Form.none,
    Menu.has_form (d := d) (k := formulas C) Form.all,?_⟩,
    fun _ _ edge ↦ ⟨edge.2.2.1,piece (make_routed _ _ _ _) edge⟩⟩
  intro W len cost
  by_cases non : Nonempty (Fin n)
  · obtain ⟨T,eq,le⟩ := concatenate D (twice w) (nonneg h) non.some W
    refine translate D (twice w) (nonneg h) W T le (cover ?_ pos)
    rw [eq,sum_twice]
    linarith [show (W.length : ℚ) ≤ C by exact_mod_cast len]
  have empty : (univ : Finset (Fin n)) = ∅ := eq_empty_of_forall_notMem
    fun v _ ↦ non ⟨v⟩
  rw [empty]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

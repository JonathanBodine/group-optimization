import GeneralDeltaIP.FlowOrder.Code
import GeneralDeltaIP.FlowOrder.Walks

/-! # A polynomial acyclic order graph for arbitrary hidden walk families -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open NetworkOpt TrimodularIP.Margin

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

theorem make_routed (k : ℕ) : (make D w h k).Routed D w := by
  intro x y mem
  have b : distance D w x y ≤ 1/4 ∧ distance D w y x ≤ 1/4 := (mem_filter.mp mem).2
  obtain ⟨p,ps,pf,pl,pg⟩ := route D w h x y (by linarith [b.1])
  obtain ⟨q,qs,qf,ql,_⟩ := route D w h y x (by linarith [b.2])
  exact ⟨p,q,ps,pf,qs,qf,pl.trans b.1,ql.trans b.2,pg⟩

private theorem translate {k b : ℕ} (W : List (Walk D)) (T : Trace (metric D w h))
    (bound : ∀ X, hits D W X ≤ T.changes X)
    {A B : Finset (Fin n)} (ch : Chain (metric D w h) k (fun X ↦ T.changes X ≤ b) A B) :
    Relation.ReflTransGen (fun X Y ↦ (make D w h k).Edge X Y ∧ hits D W X ≤ b) A B := by
  induction ch with
  | refl => exact .refl
  | @tail U V _ z ih =>
    obtain ⟨a,c,le,sub,nearby⟩ := z
    exact .tail ih ⟨⟨Menu.has_form a,Menu.has_form c,sub,nearby⟩,(bound U).trans le⟩

theorem make_covers (M k b : ℕ)
    (go : ∀ T : Trace (metric D w h), T.t T.last ≤ ↑(M+M) →
      Chain (metric D w h) k (fun X ↦ T.changes X ≤ b) univ ∅) :
    (make D w h k).Covers D w M b := by
  refine ⟨Menu.has_form (d := metric D w h) (k := k) Form.none,
    Menu.has_form (d := metric D w h) (k := k) Form.all,?_⟩
  intro W len cost
  by_cases non : Nonempty (Fin n)
  · obtain ⟨T,eq,le⟩ := concatenate D w h non.some W
    exact translate D w h W T le (go T (by
      rw [eq,Nat.cast_add]
      exact add_le_add cost (by exact_mod_cast len)))
  have empty : (univ : Finset (Fin n)) = ∅ := eq_empty_of_forall_notMem
    fun v _ ↦ non ⟨v⟩
  rw [empty]

theorem flowOrder : FlowOrder := by
  intro M
  obtain ⟨k,b,go⟩ := Trace.order (M+M)
  refine ⟨b,?_⟩
  intro Ω src n e tail head L w hs hn ht hh hl hw h
  let graph := fun i ↦ Tolls.network (tail i) (head i) (L i)
  refine ⟨fun i ↦ make (graph i) (w i) (h i) k,bitData_iff.mpr ?_,
    fun i ↦ ⟨make_covers _ _ _ M k b go,make_routed _ _ _ k⟩⟩
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have p := (bitData_iff.mp hn).pair ((bitData_iff.mp ht).pair ((bitData_iff.mp hh).pair
    ((bitData_iff.mp hl).pair (bitData_iff.mp hw))))
  exact Binary.map seed p fun _ t ↦ encode (tail := tail) (head := head) (L := L)
    k h t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd

open WallAccess

theorem Plan.Routed.potential {D : Digraph G n e} {w : Fin e → ℚ} {P : Plan n G}
    (routes : P.Routed D w)
    (zero : ∀ W : Walk D, W.finish = W.start → (W.arcs.map w).sum < 1 → W.gain = 0)
    (u : Fin n) (j : Fin e) (left : D.tail j ∈ P.close u) (right : D.head j ∈ P.close u)
    (cheap : w j ≤ 1/4) :
    D.gain j = P.tag u (D.head j) - P.tag u (D.tail j) := by
  obtain ⟨p,_,ps,pf,_,_,pl,_,pg⟩ := routes _ _ left
  obtain ⟨r,q,rs,rf,qs,qf,rl,ql,rg⟩ := routes _ _ right
  have hp : Follows D u p.arcs (D.tail j) := ps ▸ pf ▸ p.follows
  have hr : Follows D u r.arcs (D.head j) := rs ▸ rf ▸ r.follows
  have hq : Follows D (D.head j) q.arcs u := qs ▸ qf ▸ q.follows
  have a := zero ⟨u,u,p.arcs ++ j :: q.arcs,
    (follows_append ..).mpr ⟨_,hp,⟨rfl,hq⟩⟩⟩ rfl (by
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      linarith)
  have b := zero ⟨u,u,r.arcs ++ q.arcs,(follows_append ..).mpr ⟨_,hr,hq⟩⟩ rfl (by
    simp only [List.map_append,List.sum_append]
    linarith)
  simp only [Walk.gain,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at a b pg rg
  rw [← rg,← pg]
  exact eq_sub_iff_add_eq.mpr (add_right_cancel
    (show _ + (q.arcs.map D.gain).sum = _ from by rw [b,add_comm (D.gain j),add_assoc,a]))

end GroupOptimization.GeneralDeltaIP.Flow.Orders

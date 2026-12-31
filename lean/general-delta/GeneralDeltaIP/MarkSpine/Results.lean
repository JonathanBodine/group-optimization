import GeneralDeltaChallenges.MarkSpine
import GeneralDeltaIP.MarkSpine.Bridge

/-! # Hitting all connected strict majorities by a single line -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset BrambleWall DirectedPaths
open scoped Classical

namespace Spines

variable {ι V C : Type} [Fintype C] {e : C → Fin 3 → ι} {p : C → V} {D : Set ι}
  {G : Ends ι V}

theorem common {K L : Set V} (a : Big e p D K) (b : Big e p D L) :
    ∃ x, x ∈ K ∧ x ∈ L := by
  let A := (side e univ Dᶜ).filter fun c ↦ p c ∈ K
  let B := (side e univ Dᶜ).filter fun c ↦ p c ∈ L
  change Fintype.card C < 2 * A.card at a
  change Fintype.card C < 2 * B.card at b
  have hi := card_le_univ (A ∪ B)
  have eq := card_union_add_card_inter A B
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp hc
  exact ⟨p c, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩

def graph (G : Ends ι V) (D : Set ι) : Digraph V :=
  ⟨fun x y ↦ Near G Dᶜ x y ∧ x ∉ border G D ∧ y ∉ border G D⟩

theorem safe {l : List V} (chain : l.IsChain (graph G D).Adj)
    {x : V} (visit : x ∈ l) (hx : x ∉ border G D) :
    ∀ v ∈ l, v ∉ border G D := by
  match l with
  | [] => simp
  | [y] =>
    obtain rfl := List.mem_singleton.mp visit
    simpa using hx
  | y :: z :: t =>
    exact chain.induction (fun v ↦ v ∉ border G D) _ (fun {_ _} edge _ ↦ edge.2.2)
      (fun _ ↦ (List.isChain_cons_cons.mp chain).1.2.1)

theorem lineOfPath (P : DirPath (graph G D)) : Line G Dᶜ P.verts.get := by
  refine ⟨List.nodup_iff_injective_get.mp P.nodup, ?_⟩
  intro i j eq
  obtain ⟨j,hj⟩ := j
  change i.val + 1 = j at eq
  subst j
  exact (List.isChain_iff_getElem.mp P.chain i.val hj).1

end Spines

open Spines

theorem findSpine : FindSpine := by
  rintro ι C V _ _ G e p D ⟨K,off,conn,big⟩
  let good (U : Finset V) := Disjoint (U : Set V) (border G D) ∧
    Joined G Dᶜ (U : Set V) ∧ Big e p D (U : Set V)
  let ℬ := univ.filter good
  have mem (U : Finset V) : U ∈ ℬ ↔ good U := by simp [ℬ]
  have enter (L : Set V) (a : Disjoint L (border G D)) (b : Joined G Dᶜ L)
      (c : Big e p D L) : L.toFinset ∈ ℬ := by
    rw [mem]
    simpa only [good, Set.coe_toFinset] using And.intro a (And.intro b c)
  have br : SimpleIsIntersectingBramble (graph G D) ℬ := by
    constructor
    · intro U hU
      obtain ⟨ha,hb,hc⟩ := (mem U).mp hU
      obtain ⟨x,hx,_⟩ := common hc hc
      refine strong ⟨x,hx⟩ fun P step ↦ hb P ?_
      exact fun u hu v hv edge ↦ step u hu v hv
        ⟨edge,Set.disjoint_left.mp ha hu,Set.disjoint_left.mp ha hv⟩
    · intro U hU W hW
      obtain ⟨x,hx,hy⟩ := common ((mem U).mp hU).2.2 ((mem W).mp hW).2.2
      exact ⟨x, mem_inter.mpr ⟨hx,hy⟩⟩
  have hK := enter K off conn big
  obtain ⟨P,hp⟩ := hit br ⟨_,hK⟩
  refine ⟨_,P.verts.get,lineOfPath P,Set.disjoint_left.mpr ?_,?_⟩
  · obtain ⟨v,hv⟩ := hp _ hK
    obtain ⟨hk,hl⟩ := mem_inter.mp hv
    have hv' := Set.disjoint_left.mp off (Set.mem_toFinset.mp hk)
    rintro _ ⟨i,rfl⟩
    exact safe P.chain (List.mem_toFinset.mp hl) hv' _ (List.get_mem _ i)
  · intro L a b c
    obtain ⟨x,hx⟩ := hp _ (enter L a b c)
    obtain ⟨hl,hv⟩ := mem_inter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    exact ⟨i, Set.mem_toFinset.mp hl⟩

end GroupOptimization.GeneralDeltaIP.Mark

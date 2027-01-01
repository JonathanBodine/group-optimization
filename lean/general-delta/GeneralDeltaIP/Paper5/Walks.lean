import GeneralDeltaIP.Paper5.Tests
import GeneralDeltaIP.FlowEquality.Sheet
import GeneralDeltaIP.FlowEquality.Words
import GroupOptimization.EP.WallReturns

/-! # Reversing port walks and separating the readings reachable from one side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

open WallAccess
open private flip reverse_follows from GeneralDeltaIP.FlowEquality.Sheet

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X : Finset V} {d a : Bool} {g : G}

theorem reversePath (W : Walk (gainLift f γ)) (safe : W.Avoids (both X)) :
    ∃ P : Walk (gainLift f γ), P.start = mate W.finish ∧ P.finish = mate W.start ∧
      P.Avoids (both X) ∧ P.gain = W.gain := by
  let P : Walk (gainLift f γ) := ⟨_,_,_,reverse_follows W.follows⟩
  refine ⟨P,rfl,rfl,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fun h ↦ safe _ (finish_mem_verts W) (in_both.mpr (by simpa only [in_both, P, mate] using h))
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    change e ∈ W.arcs.reverse.map flip at he
    obtain ⟨e,hre,rfl⟩ := List.mem_map.mp he
    have eq : (gainLift f γ).head (flip e) = mate ((gainLift f γ).tail e) := by
      rcases e with ⟨i,_|_⟩ <;> simp [gainLift,mate] <;> rfl
    rw [eq]
    exact fun h ↦ safe _ (tail_mem_verts W (List.mem_reverse.mp hre)) (in_both.mpr (by simpa only [in_both, P, mate] using h))
  simp only [P,Walk.gain,List.map_map,List.map_reverse,List.sum_reverse]
  rfl

theorem reversePassage (h : Passage f γ τ X d a g) : Passage f γ τ X a d g := by
  obtain ⟨i,j,W,st,en,safe,rfl⟩ := h
  obtain ⟨P,x,y,t,r⟩ := reversePath W safe
  exact ⟨j,i,P,by rw [x,en,mate_twice],by rw [y,st],t,r⟩

def PortReach (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V)
    (d : Bool) (x : State V) :=
  ∃ (i : Fin w) (W : Walk (gainLift f γ)), W.start = τ (d,i) ∧ W.finish = x ∧ W.Avoids (both X)

theorem reachDisjoint (no : ∀ g, ¬ Passage f γ τ X d d g)
    {x : State V} (r : PortReach f γ τ X d x) (s : PortReach f γ τ X d (mate x)) : False := by
  obtain ⟨i,P,st,en,h⟩ := r
  obtain ⟨j,Q,u,v,k⟩ := s
  obtain ⟨R,a,b,l,_⟩ := reversePath Q k
  have link : P.finish = R.start := by rw [en,a,v,mate_twice]
  exact no _ ⟨i,j,joinWalks P R link,st,by change R.finish = _; rw [b,u],
    joinWalks_avoids P R link h l,rfl⟩

theorem turn {x y : State V} (edge : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i,h⟩ := edge
  refine ⟨i,?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨mate_twice _,mate_twice _⟩

theorem reachLeaf (sep : Separated τ) (leaves : Leaves f τ)
    {z : Bool × Fin w} (r : PortReach f γ τ X d (τ z)) : z.1 = d := by
  obtain ⟨i,W,st,en,safe⟩ := r
  have hz := finish_mem_verts W
  rw [en] at hz
  rcases List.mem_cons.mp hz with h | h
  · exact congrArg Prod.fst (sep (congrArg Prod.fst (h.trans st)))
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  have edge : (directed f).Adj ((gainLift f γ).tail e) ((gainLift f γ).head e) :=
    ⟨e.1,reading f γ e⟩
  rw [eq] at edge
  exact (mate_distinct _ (leaves z _ _ (turn edge) rfl)).elim

end GroupOptimization.GeneralDeltaIP.Paper.S5

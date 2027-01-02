import Challenges.DeltaModularIP.Shared.Fence
import GroupOptimization.DeltaModularIP.Defs

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E] [Fintype G]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w w' : ℕ}

theorem marking_aux_last {x y : State V} {l : List (E × Bool)}
    (h : Follows (cover H) x l y) :
    (x :: l.map (cover H).head)[l.length]? = some y := by
  induction l generalizing x with
  | nil => simp [Follows] at h; simp [h]
  | cons e l ih =>
    rw [Follows] at h
    exact ih h.2

theorem marking_aux_finish (L : ArcPath (cover H)) : L.finish ∈ sites L :=
  List.mem_of_getElem? (marking_aux_last L.follows)

def thinningToLabelZero_aux_pos (u : Cell r w) :=
  if u.1.val % 2 = 0 then u.2.val else w - 1 - u.2.val

local notation "pos" => thinningToLabelZero_aux_pos

def thinningToLabelZero_aux_lift (j : Fin w ↪o Fin w') (u : Cell r w) :
    Cell r w' := (u.1, j u.2)

local notation "liftC" => thinningToLabelZero_aux_lift

theorem thinningToLabelZero_aux_step (u v : Cell r w) (h : pos u < pos v) :
    ∃ z, Across u z := by
  unfold thinningToLabelZero_aux_pos at h
  by_cases e : u.1.val % 2 = 0
  · refine ⟨(u.1, ⟨u.2.val+1, ?_⟩), rfl, by simp [e]⟩
    split_ifs at h <;> omega
  · have h₁ : 0 < u.2.val := by split_ifs at h <;> omega
    refine ⟨(u.1, ⟨u.2.val-1, by omega⟩), rfl, ?_⟩
    simp [e]
    omega

/-- A walk restricted to specified arcs and sites. -/
def thinningToLabelZero_aux_route (H : SignedGraph V E) (S : Set (State V))
    (A : Set (E × Bool)) (x y : State V) :=
  ∃ l, Follows (cover H) x l y ∧ (∀ a ∈ l, a ∈ A) ∧
    ∀ z ∈ x :: l.map (cover H).head, z ∈ S

local notation "Route" => thinningToLabelZero_aux_route

theorem thinningToLabelZero_aux_append {x y z : State V} {S : Set (State V)}
    {A : Set (E × Bool)} (h : Route H S A x y) (k : Route H S A y z) :
    Route H S A x z := by
  obtain ⟨l,hl,al,sl⟩ := h
  obtain ⟨m,hm,am,sm⟩ := k
  refine ⟨l ++ m, ?_, ?_, ?_⟩
  · clear sl al
    induction l generalizing x with
    | nil => simp [Follows] at hl; simpa [hl]
    | cons a l ih =>
      rw [Follows] at hl
      exact ⟨hl.1, ih hl.2⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (al _) (am _)
  · intro v hv
    rw [List.map_append, ← List.cons_append] at hv
    exact (List.mem_append.mp hv).elim (sl _) fun h ↦ sm _ (List.mem_cons_of_mem _ h)

private theorem thinningToLabelZero_aux_suffix {x y z : State V} {l : List (E × Bool)}
    (h : Follows (cover H) x l y) (hz : z ∈ x :: l.map (cover H).head) :
    ∃ m, Follows (cover H) z m y ∧ m <:+ l ∧
      (z :: m.map (cover H).head) <:+ (x :: l.map (cover H).head) := by
  induction l generalizing x with
  | nil =>
    simp at hz
    subst z
    exact ⟨[], h, List.suffix_rfl, List.suffix_rfl⟩
  | cons a l ih =>
    rw [List.map_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, h, List.suffix_rfl, List.suffix_rfl⟩
    rw [Follows] at h
    obtain ⟨m,hm,hl,hs⟩ := ih h.2 hz
    exact ⟨m,hm,hl.trans (List.suffix_cons _ _), hs.trans (List.suffix_cons _ _)⟩

theorem thinningToLabelZero_aux_path {x y : State V} {S : Set (State V)}
    {A : Set (E × Bool)} (h : Route H S A x y) :
    ∃ P : ArcPath (cover H), P.start = x ∧ P.finish = y ∧
      (∀ a ∈ P.arcs, a ∈ A) ∧ sites P ⊆ S := by
  obtain ⟨l,h,ha,hs⟩ := h
  induction l generalizing x with
  | nil => exact ⟨⟨⟨x,y,[],h⟩, by simp [Walk.verts]⟩, rfl, rfl, ha, fun _ ↦ hs _⟩
  | cons a l ih =>
    rw [Follows] at h
    rw [List.map_cons] at hs
    obtain ⟨⟨⟨u,v,m,hm⟩,nd⟩,eu,ev,ar,st⟩ := ih h.2
      (fun e he ↦ ha e (List.mem_cons_of_mem _ he)) (fun z hz ↦ hs z (List.mem_cons_of_mem _ hz))
    change u = (cover H).head a at eu
    change v = y at ev
    subst y
    change (u :: m.map (cover H).head).Nodup at nd
    by_cases hx : x ∈ u :: m.map (cover H).head
    · obtain ⟨t,ht,at',st'⟩ := thinningToLabelZero_aux_suffix hm hx
      exact ⟨⟨⟨x,v,t,ht⟩, nd.sublist st'.sublist⟩, rfl, rfl,
        fun e he ↦ ar _ (at'.subset he), fun _ hz ↦ st (st'.subset hz)⟩
    · subst u
      refine ⟨⟨⟨x,v,a::m,?_⟩,?_⟩,rfl,rfl,?_,?_⟩
      · exact ⟨h.1,hm⟩
      · exact List.nodup_cons.mpr ⟨hx,nd⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ha _ List.mem_cons_self
        · exact ar _ he
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hs _ List.mem_cons_self
        · exact st hz

end
end GroupOptimization.DeltaModularIP
end

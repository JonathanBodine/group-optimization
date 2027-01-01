import GeneralDeltaChallenges.AstraWalksMarks
import GeneralDeltaIP.MarkedLinks.Results

/-! # Communication in the lift after physical deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Marks

open GeneralDeltaIP.Flow DirectedPaths Finset BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D : Digraph (State V)}

theorem Route.trans (h : Route f X x y) (k : Route f X y z) : Route f X x z :=
  ⟨h.1, h.2.trans k.2⟩

theorem Communicate.trans (h : Communicate f X x y) (k : Communicate f X y z) :
    Communicate f X x z := ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem Communicate.symm (h : Communicate f X x y) : Communicate f X y x := ⟨h.2, h.1⟩

theorem along (h : L.IsChain (directed f).Adj) (ne : L ≠ [])
    (avoid : Disjoint (used L) X) :
    ∀ x ∈ L, Route f X (L.head ne) x := by
  have safe (x) (hx : x ∈ L) : x.1 ∉ X :=
    disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have chain : L.IsChain (fun u v ↦ (directed f).Adj u v ∧ v.1 ∉ X) :=
    h.imp_of_mem_imp fun _ _ _ hv e ↦ ⟨e,safe _ hv⟩
  exact chain.induction (Route f X (L.head ne)) L
    (fun _ _ e r ↦ ⟨r.1, r.2.tail e⟩) (fun _ ↦ ⟨safe _ (List.head_mem ne), .refl⟩)

theorem back (h : L.IsChain (directed f).Adj) (ne : L ≠ [])
    (avoid : Disjoint (used L) X) :
    ∀ x ∈ L, Route f X x (L.getLast ne) := by
  have safe (x) (hx : x ∈ L) : x.1 ∉ X :=
    disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have chain : L.reverse.IsChain (fun u v ↦ (directed f).Adj v u ∧ v.1 ∉ X) :=
    List.isChain_reverse.mpr (h.imp_of_mem_imp fun _ _ hv _ e ↦ ⟨e,safe _ hv⟩)
  intro x hx
  exact chain.induction (fun v ↦ Route f X v (L.getLast ne)) L.reverse
    (fun _ _ e r ↦ ⟨e.2, r.2.head ⟨e.1,r.1⟩⟩)
    (fun _ ↦ by rw [List.head_reverse]; exact ⟨safe _ (List.getLast_mem ne), .refl⟩)
    x (List.mem_reverse.mpr hx)

theorem pathRoute (p : DirPath D) (le : D ≤ directed f) (avoid : Disjoint (used p.verts) X) :
    Route f X p.start p.finish :=
  along (p.chain.imp fun _ _ e ↦ le e) p.nonempty avoid _ (List.getLast_mem p.nonempty)

theorem through (h : SimpleIsStronglyConnectedSet (directed f) S)
    (avoid : Disjoint (sites S) X) (hx : x ∈ S) (hy : y ∈ S) : Route f X x y := by
  obtain ⟨P,rfl,rfl,sub⟩ := h.2 x hx y hy
  refine pathRoute P le_rfl (Disjoint.mono_left ?_ avoid)
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact mem_image_of_mem _ (sub z hz)

theorem withinSet (h : SimpleIsStronglyConnectedSet (directed f) S)
    (avoid : Disjoint (sites S) X) (hx : x ∈ S) (hy : y ∈ S) : Communicate f X x y :=
  ⟨through h avoid hx hy, through h avoid hy hx⟩

theorem Component.comm (c : Component f X S) (hx : x ∈ S) (hy : y ∈ S) :
    Communicate f X x y := withinSet c.strong c.outside hx hy

theorem Route.avoids (Z : Finset (State V)) (r : Route f (sites Z) x y) :
    WalkAvoiding (directed f) x y Z := by
  obtain ⟨safe,h⟩ := r
  induction h with
  | refl =>
    refine ⟨⟨[x],by simp,by simp⟩,rfl,rfl,?_⟩
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact fun hit ↦ safe (mem_image_of_mem _ hit)
  | @tail v w h e ih =>
    obtain ⟨p,rfl,rfl,avoid⟩ := ih
    have ch : (p.verts ++ [w]).IsChain (directed f).Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using e.1
    refine ⟨⟨_,by simp,ch⟩,List.head_append_of_ne_nil p.nonempty,
      List.getLast_append_singleton _,?_⟩
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact avoid u h
    rw [List.mem_singleton.mp h]
    exact fun hit ↦ e.2 (mem_image_of_mem _ hit)

private theorem endpoint (sheet : Sheet S) (sub : sites S ⊆ A)
    (small : (A.filter (fun v ↦ ¬Good f X (Ω X) v)).card < S.card) :
    ∃ x ∈ S, Good f X (Ω X) x.1 := by
  by_contra! miss
  refine small.not_ge (sheet.card_sites.symm.trans_le (card_le_card ?_))
  intro v hv
  refine mem_filter.mpr ⟨sub hv, ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact miss x hx

open private joins_of_avoiding from GeneralDeltaIP.MarkedLinks.Results

theorem linking : Linking := by
  intro V I _ f L A Ω d M S T hs ht sa ta n ns nt
  apply joins_of_avoiding
  intro Z small
  have size : (sites Z).card < n := card_image_le.trans_lt small
  have lt := size.trans_le (ns.trans (hs.card_sites.symm.trans_le ((card_le_card sa).trans_eq M.card)))
  obtain ⟨y, hy⟩ := M.exists_state _ lt
  have bound := (M.bad _ lt).trans_lt size
  obtain ⟨s, sm, su⟩ := endpoint hs sa (bound.trans_le ns)
  obtain ⟨t, tm, tu⟩ := endpoint ht ta (bound.trans_le nt)
  exact ⟨s, sm, t, tm, ((su.2 s rfl y hy).1.trans (tu.2 t rfl y hy).2).avoids Z⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Marks

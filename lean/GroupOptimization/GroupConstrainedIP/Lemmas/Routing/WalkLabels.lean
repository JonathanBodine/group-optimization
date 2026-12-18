import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Flat

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G Q : Type} [AddCommGroup G] [AddCommGroup Q]
  {D : GainMultidigraph V E G} {U : Region V E} {I O : Finset V}
  {g : E → G} {π : G →+ Q} {u v : V} {xs : List E}

private theorem injMap {f : E → V} (h : (xs.map f).Nodup) : Set.InjOn f xs.toFinset :=
  fun _ ha _ hb ↦ List.inj_on_of_nodup_map h (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

theorem pathRoute (g : E → G) (fw : Follows D u xs v) (hs : ∀ e ∈ xs, e ∈ U.edges)
    (hn : (u :: xs.map D.head).Nodup) : Route D U g {u} {v} (xs.map g).sum := by
  have he := follows_vertices fw
  have hi := (List.nodup_append'.mp (he.symm ▸ hn : (xs.map D.tail ++ [v]).Nodup))
  have ho := List.nodup_cons.mp hn
  refine ⟨xs.toFinset,fun e h ↦ hs _ (List.mem_toFinset.mp h),⟨injMap hi.1,
    injMap ho.2,disjoint_singleton_right.mpr ?_,disjoint_singleton_right.mpr ?_,?_⟩,
    List.sum_toFinset _ (hi.1.of_map _)⟩
  · simpa using (show v ∉ xs.map D.tail from fun h ↦ hi.2.2 h List.mem_cons_self)
  · simpa using ho.1
  · ext i
    simpa [or_comm] using (show i ∈ xs.map D.tail ++ [v] ↔ i ∈ u :: xs.map D.head by rw [he])

theorem cycleRoute (g : E → G) (fw : Follows D u xs u) (hs : ∀ e ∈ xs, e ∈ U.edges)
    (hn : (xs.map D.head).Nodup) : Route D U g ∅ ∅ (xs.map g).sum := by
  have perm : (xs.map D.tail).Perm (xs.map D.head) := by
    apply List.Perm.cons_inv (a := u)
    exact List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq (follows_vertices fw))
  have ht := perm.nodup_iff.mpr hn
  refine ⟨xs.toFinset,fun e h ↦ hs _ (List.mem_toFinset.mp h),⟨injMap ht,
    injMap hn,by simp,by simp,?_⟩, List.sum_toFinset _ (ht.of_map _)⟩
  ext i
  simpa using perm.mem_iff (a := i)

omit [AddCommGroup G] in
theorem splitAt (fw : Follows D u xs v) {a : V} (h : a ∈ u :: xs.map D.head) :
    ∃ ys zs, xs = ys ++ zs ∧ Follows D u ys a ∧ Follows D a zs v := by
  induction xs generalizing u with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],[],rfl,rfl,fw⟩
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],_,rfl,rfl,fw⟩
    obtain ⟨ys,zs,rfl,h1,h2⟩ := ih fw.2 h
    exact ⟨e::ys,zs,rfl,⟨fw.1,h1⟩,h2⟩

theorem simplify (closed : ∀ x, Route D U g ∅ ∅ x → π x = 0)
    (fw : Follows D u xs v) (hs : ∀ e ∈ xs, e ∈ U.edges) :
    ∃ ys, Follows D u ys v ∧ (∀ e ∈ ys, e ∈ U.edges) ∧ (u :: ys.map D.head).Nodup ∧
      π (xs.map g).sum = π (ys.map g).sum := by
  induction xs generalizing u with
  | nil => exact ⟨[],fw,hs,by simp,rfl⟩
  | cons e es ih =>
    obtain ⟨ys,hy,sy,ny,eq⟩ := ih fw.2 (fun a ha ↦ hs a (List.mem_cons_of_mem _ ha))
    have he := hs e List.mem_cons_self
    by_cases hu : u ∈ D.head e :: ys.map D.head
    · obtain ⟨a,b,rfl,ha,hb⟩ := splitAt hy hu
      rw [List.map_append,← List.cons_append] at ny
      have nap := List.nodup_append'.mp ny
      have h1 : Follows D u (e::a) u := ⟨fw.1,ha⟩
      have h2 : ∀ i ∈ e::a, i ∈ U.edges := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact he
        exact sy _ (List.mem_append_left _ h)
      have zero := closed _ (cycleRoute g h1 h2 nap.1)
      have hn : (u :: b.map D.head).Nodup := by
        have mem : u ∈ D.head e :: a.map D.head := by
          rw [← follows_vertices ha]; simp
        exact List.nodup_cons.mpr ⟨fun h ↦ nap.2.2 mem h,nap.2.1⟩
      refine ⟨b,hb,fun i h ↦ sy _ (List.mem_append_right _ h),hn,?_⟩
      simp only [List.map_cons,List.sum_cons,map_add] at zero ⊢
      rw [eq,List.map_append,List.sum_append,map_add,← add_assoc,zero,zero_add]
    refine ⟨e::ys,⟨fw.1,hy⟩,?_,List.nodup_cons.mpr ⟨hu,ny⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact he
      exact sy i h
    simp [eq]

/-- Reachability from the input terminals and to the output terminals. -/
def Access (D : GainMultidigraph V E G) (U : Region V E) (I O : Finset V) :=
  ∀ a ∈ U.nodes,
    (∃ i ∈ I, ∃ xs, Follows D i xs a ∧ ∀ e ∈ xs, e ∈ U.edges) ∧
    (∃ j ∈ O, ∃ ys, Follows D a ys j ∧ ∀ e ∈ ys, e ∈ U.edges)

theorem potential (h : Flat D U I O g π 1) (z : Flat D U I O g π 0)
    (link : Complete D U I O) (hi : 2 ≤ I.card) (ho : 2 ≤ O.card)
    (valid : U.Subgraph D) (reach : Access D U I O) :
    ∃ p : V → Q, ∀ e ∈ U.edges, π (g e) = p (D.head e) - p (D.tail e) := by
  obtain ⟨a,b,price⟩ := h.endpoints link hi ho
  have hz (x : G) := z.cycles (x := x) (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have every {u v xs} (hu : u ∈ I) (hv : v ∈ O) (fw : Follows D u xs v)
      (hs : ∀ e ∈ xs, e ∈ U.edges) : π (xs.map g).sum = b v - a u := by
    obtain ⟨ys,hy,sy,ny,eq⟩ := simplify hz fw hs
    exact eq.trans (price _ hu _ hv _ (pathRoute _ hy sy ny))
  choose start hstart pre hpre mem using fun u : U.nodes ↦ (reach u u.2).1
  let p := fun u ↦ if t : u ∈ U.nodes then a (start ⟨u,t⟩) + π ((pre ⟨u,t⟩).map g).sum else 0
  have suffix {u v ys} (hu : u ∈ U.nodes) (hv : v ∈ O) (fw : Follows D u ys v)
      (hs : ∀ e ∈ ys, e ∈ U.edges) : p u + π (ys.map g).sum = b v := by
    have f := (follows_append (pre ⟨u,hu⟩) ys).mpr ⟨_,hpre _,fw⟩
    have eq := every (hstart _) hv f (by
      intro e he
      exact (List.mem_append.mp he).elim (mem _ _) (hs _))
    simp only [List.map_append,List.sum_append,map_add] at eq
    simp only [p,dite_eq_left hu,add_assoc,eq]
    abel
  refine ⟨p,fun e he ↦ ?_⟩
  obtain ⟨ht,hh⟩ := valid e he
  obtain ⟨j,hj,ys,fy,sy⟩ := (reach _ hh).2
  have e1 := suffix hh hj fy sy
  have e2 := suffix ht hj (ys := e::ys) ⟨rfl,fy⟩ (fun i h ↦ by
    rcases List.mem_cons.mp h with rfl|h
    · exact he
    exact sy _ h)
  rw [List.map_cons,List.sum_cons,map_add,← add_assoc,← e1] at e2
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm];exact add_right_cancel e2)

end GroupOptimization.GroupConstrainedIP.Routing

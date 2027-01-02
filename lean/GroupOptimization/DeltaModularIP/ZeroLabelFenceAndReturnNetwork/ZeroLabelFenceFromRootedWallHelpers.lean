import GroupOptimization.DeltaModularIP.DirectedGridTheorem
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.MarkingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

theorem zeroLabelFenceFromRootedWall_aux_join (h : Reaches H Y x y) (k : Reaches H Y y z) :
    Reaches H Y x z := by
  obtain ⟨L,rfl,rfl,hL⟩ := h
  obtain ⟨M,he,rfl,hM⟩ := k
  refine ⟨⟨L.start,M.finish,L.arcs ++ M.arcs,
    (follows_append ..).mpr ⟨_, L.follows, he ▸ M.follows⟩⟩,rfl,rfl,?_⟩
  intro u hu
  simp only [Walk.verts, List.map_append, ← List.cons_append, List.mem_append] at hu
  exact hu.elim (hL _) fun hx ↦ hM _ (List.mem_cons_of_mem _ hx)

theorem zeroLabelFenceFromRootedWall_aux_refl (H : SignedGraph V E) (hx : x.1 ∉ Y) : Reaches H Y x x :=
  ⟨⟨x,x,[],rfl⟩,rfl,rfl,by simpa [Survives,Walk.verts]⟩

theorem zeroLabelFenceFromRootedWall_aux_slice {l : List (E × Bool)}
    (hl : Follows (cover H) x l y) (surv : ∀ u ∈ x :: l.map (cover H).head, u.1 ∉ Y)
    (hz : z ∈ x :: l.map (cover H).head) :
    Reaches H Y x z ∧ Reaches H Y z y := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, List.mem_singleton] at hz
    subst z
    exact ⟨zeroLabelFenceFromRootedWall_aux_refl _ (surv _ List.mem_cons_self), ⟨⟨_,_,[],hl⟩,rfl,rfl,surv⟩⟩
  | cons a l ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨zeroLabelFenceFromRootedWall_aux_refl _ (surv _ List.mem_cons_self), ⟨⟨_,_,_,hl⟩,rfl,rfl,surv⟩⟩
    rw [Follows] at hl
    obtain ⟨h,k⟩ := ih hl.2 (fun _ h ↦ surv _ (List.mem_cons_of_mem _ h)) hz
    refine ⟨zeroLabelFenceFromRootedWall_aux_join ?_ h,k⟩
    refine ⟨⟨x,_,[a],⟨hl.1,rfl⟩⟩,rfl,rfl,?_⟩
    intro u hu
    apply surv
    simp only [Walk.verts, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    exact hu.elim (fun h ↦ List.mem_cons.mpr (.inl h)) fun h ↦
      List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h))

theorem zeroLabelFenceFromRootedWall_aux_reverse (h : Reaches H Y x y) : Reaches H Y (mate y) (mate x) := by
  obtain ⟨⟨s,t,l,hl⟩,rfl,rfl,h⟩ := h
  change ∀ z ∈ s :: l.map (cover H).head, z.1 ∉ Y at h
  change Reaches H Y (mate t) (mate s)
  induction l generalizing s with
  | nil =>
    rw [Follows] at hl
    subst t
    exact zeroLabelFenceFromRootedWall_aux_refl _ (h s List.mem_cons_self)
  | cons a l ih =>
    rw [Follows] at hl
    apply zeroLabelFenceFromRootedWall_aux_join (ih _ hl.2 (fun _ hz ↦ h _ (List.mem_cons_of_mem _ hz)))
    rw [← hl.1] at h ⊢
    have ht := h _ List.mem_cons_self
    have hh := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have back : Follows (cover H) (mate ((cover H).head a)) [(a.1,!a.2)]
        (mate ((cover H).tail a)) := by
      rcases a with ⟨e,_|_⟩ <;> simp [Follows,cover,SignedCycles.cover,mate]
    refine ⟨⟨_,_,_,back⟩,rfl,rfl,?_⟩
    intro u hu
    change u ∈ mate ((cover H).head a) :: [(cover H).head (a.1,!a.2)] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hh
    · rw [List.mem_singleton.mp hu, show (cover H).head (a.1,!a.2) =
        mate ((cover H).tail a) from back.2]
      exact ht

omit [Fintype G] in
theorem zeroLabelFenceFromRootedWall_aux_component {Ω : Finset V → Set (State V)} {γ : E → G} {l : ℕ}
    (gen : Generating H γ l Ω) {X : Finset V} (size : X.card ≤ l)
    (hx : x ∈ Ω X) : WithComponent H Ω X x := by
  obtain ⟨z,_,hz⟩ := (gen X size).1
  intro y hy
  obtain ⟨a,b⟩ := (hz _).mp hx
  obtain ⟨c,d⟩ := (hz _).mp hy
  exact ⟨zeroLabelFenceFromRootedWall_aux_join b c,zeroLabelFenceFromRootedWall_aux_join d a⟩

theorem zeroLabelFenceFromRootedWall_aux_stateAtom (F : Grid Ξ shape r w) {S : Set (Cell r w)}
    (hx : x ∈ F.states S) :
    ∃ a ∈ F.atoms, a.src ∈ S ∧ a.dst ∈ S ∧ x.1 ∈ a.vertices := by
  have cell (u) (hu : u ∈ S) (h : x ∈ sites (F.ξ u)) :
      ∃ a ∈ F.atoms, a.src ∈ S ∧ a.dst ∈ S ∧ x.1 ∈ a.vertices := by
    by_cases e : x ∈ ({(F.ξ u).start,(F.ξ u).finish} : Set _)
    · refine ⟨⟨u,u,{x.1}⟩,⟨Set.singleton_nonempty _,.inl ⟨u,?_⟩⟩,hu,hu,rfl⟩
      rcases e with rfl | e
      · exact .inl rfl
      · rw [Set.mem_singleton_iff.mp e]; exact .inr (.inl rfl)
    have hi : x.1 ∈ Prod.fst '' interior (F.ξ u) := ⟨x,⟨h,e⟩,rfl⟩
    exact ⟨⟨u,u,_⟩,⟨⟨_,hi⟩,.inl ⟨u,.inr (.inr rfl)⟩⟩,hu,hu,hi⟩
  rcases hx with ⟨u,hu,h⟩ | ⟨d,hs,ht,h⟩
  · exact cell u hu h
  by_cases e : x ∈ ({(F.gap d).start,(F.gap d).finish} : Set _)
  · rcases e with h | h
    · exact cell _ hs (by rw [h,(F.links d).2.2.1]; exact marking_aux_finish _)
    · exact cell _ ht (by rw [Set.mem_singleton_iff.mp h,(F.links d).2.2.2]; exact List.mem_cons_self)
  have hi : x.1 ∈ Prod.fst '' interior (F.gap d) := ⟨x,⟨h,e⟩,rfl⟩
  exact ⟨⟨_,_,_⟩,⟨⟨_,hi⟩,.inr ⟨d,rfl⟩⟩,hs,ht,hi⟩

theorem zeroLabelFenceFromRootedWall_aux_spare {n : ℕ} (X : Finset V) (hn : X.card < n)
    (S : Fin n → Set (Cell r w)) (disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (F : Grid Ξ shape r w) :
    ∃ i, ∀ x ∈ F.states (S i), x.1 ∉ X := by
  by_contra! h
  choose x hx hit using h
  choose a ha hs ht hv using fun i ↦ zeroLabelFenceFromRootedWall_aux_stateAtom F (hx i)
  have inj : Function.Injective (fun i ↦ (x i).1) := by
    intro i j he
    change (x i).1 = (x j).1 at he
    have eq := marking_aux_partition (ha i) (ha j) (hv i) (by rw [he]; exact hv j)
    by_contra ne
    exact Set.disjoint_left.mp (disj ne) (hs i) (by rw [eq]; exact hs j)
  have := Fintype.card_le_of_injective (fun i ↦ (⟨(x i).1,hit i⟩ : X))
    (fun _ _ he ↦ inj (congrArg Subtype.val he))
  simp at this
  omega

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

def zeroLabelFenceFromRootedWall_aux_safe (F : Grid Ξ shape r w) (Y : Set V) (S : Set (Cell r w)) :=
  ∀ x ∈ F.states S, x.1 ∉ Y

theorem zeroLabelFenceFromRootedWall_aux_cross {u : Cell r w} {S : Set (Cell r w)}
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y S) (hu : u ∈ S) :
    Reaches H Y (F.ξ u).start (F.ξ u).finish :=
  ⟨_,rfl,rfl,fun x hx ↦ h x (.inl ⟨u,hu,hx⟩)⟩

theorem zeroLabelFenceFromRootedWall_aux_gap {u v : Cell r w} {S : Set (Cell r w)}
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y S) (hu : u ∈ S) (hv : v ∈ S)
    (e : Across u v ∨ Down shape u v) :
    Reaches H Y (F.ξ u).finish (F.ξ v).start := by
  let d : Gap shape r w := ⟨u,v,e⟩
  exact ⟨(F.gap d).toWalk,(F.links d).2.2.1,(F.links d).2.2.2,
    fun x hx ↦ h x (.inr ⟨d,hu,hv,hx⟩)⟩

theorem zeroLabelFenceFromRootedWall_aux_ringSeg {S : Set (Cell r w)}
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y S) (j : Fin w) (i k : Fin r) (le : i ≤ k)
    (inside : ∀ z, i ≤ z → z ≤ k → (z,j) ∈ S) :
    Reaches H Y (F.ξ (i,j)).start (F.ξ (k,j)).finish := by
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero =>
    have e : i = ⟨0,hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero le)
    subst i
    exact zeroLabelFenceFromRootedWall_aux_cross h (inside _ le_rfl le_rfl)
  | succ k ih =>
    rcases le.eq_or_lt with eq|lt
    · subst i; exact zeroLabelFenceFromRootedWall_aux_cross h (inside _ le_rfl le_rfl)
    let z : Fin r := ⟨k,by omega⟩
    have iz : i ≤ z := Nat.le_of_lt_succ lt
    have zk : z ≤ ⟨k+1,hk⟩ := Nat.le_succ _
    have a := inside z iz zk
    have b := inside _ le le_rfl
    exact zeroLabelFenceFromRootedWall_aux_join (ih z.isLt iz (fun _ hi hz ↦ inside _ hi (hz.trans zk)))
      (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_gap h a b (.inr ⟨rfl,.inl rfl⟩)) (zeroLabelFenceFromRootedWall_aux_cross h b))

theorem zeroLabelFenceFromRootedWall_aux_spoke {S : Set (Cell r w)} (safe : zeroLabelFenceFromRootedWall_aux_safe F Y S)
    (i : Fin r) (j k : Fin w) (dir : if i.val % 2 = 0 then j ≤ k else k ≤ j)
    (inside : ∀ z : Fin w, min j k ≤ z → z ≤ max j k → (i,z) ∈ S) :
    Reaches H Y (F.ξ (i,j)).start (F.ξ (i,k)).finish ∧
    Reaches H Y (F.ξ (i,j)).start (F.ξ (i,k)).start ∧
    Reaches H Y (F.ξ (i,j)).finish (F.ξ (i,k)).finish := by
  generalize he : Nat.dist j.val k.val = n
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases eq : j = k
    · subst j
      have hk := inside k (min_le_left ..) (le_max_left ..)
      exact ⟨zeroLabelFenceFromRootedWall_aux_cross safe hk,zeroLabelFenceFromRootedWall_aux_refl _ (safe _ (.inl ⟨_,hk,List.mem_cons_self⟩)),
        zeroLabelFenceFromRootedWall_aux_refl _ (safe _ (.inl ⟨_,hk,marking_aux_finish _⟩))⟩
    have lt : thinningToLabelZero_aux_pos (i,j) < thinningToLabelZero_aux_pos (i,k) := by
      simp only [thinningToLabelZero_aux_pos]
      split at dir <;> split_ifs <;> omega
    obtain ⟨⟨i',z⟩,hz⟩ := thinningToLabelZero_aux_step _ _ lt
    have e : i = i' := hz.1
    subst i'
    have hz' : if i.val % 2 = 0 then j.val + 1 = z.val else z.val + 1 = j.val := hz.2
    have bet : min j k ≤ z ∧ z ≤ max j k := by
      simp only [Fin.le_def, Fin.val_min, Fin.val_max]
      split_ifs at dir hz' <;> omega
    have h₁ := inside j (min_le_left ..) (le_max_left ..)
    have h₂ := inside z bet.1 bet.2
    have tail := ih (Nat.dist z.val k.val) (by
      unfold Nat.dist at *
      split_ifs at dir hz' <;> omega) z (by split_ifs at * <;> omega)
      (fun a l m ↦ inside _ ((le_min bet.1 (min_le_right ..)).trans l)
        (m.trans (max_le bet.2 (le_max_right ..)))) rfl
    have step := zeroLabelFenceFromRootedWall_aux_gap safe h₁ h₂ (.inl hz)
    have start := zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross safe h₁) step
    exact ⟨zeroLabelFenceFromRootedWall_aux_join start tail.1,zeroLabelFenceFromRootedWall_aux_join start tail.2.1,zeroLabelFenceFromRootedWall_aux_join step tail.1⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

theorem zeroLabelFenceFromRootedWall_aux_mates (Ξ : OneState H) {x : State V} (hx : x ∈ Ξ.states) :
    mate x ∉ Ξ.states := by
  intro h
  have he := congrArg Prod.snd (Ξ.one h hx rfl)
  change -x.2 = x.2 at he
  rcases Int.units_eq_one_or x.2 with e | e <;> rw [e] at he <;> revert he <;> decide

/-- Lemma H.1 (the forward application of the set version of Menger's theorem)
in the double cover. Project the deleted states to the vertices of H
and retain the arc identities when lifting the linkage. -/
theorem zeroLabelFenceFromRootedWall_aux_menger [Fintype V] (H : SignedGraph V E)
    (S T : Set (State V)) (n : ℕ)
    (surv : ∀ X : Finset V, X.card < n → ∃ x ∈ S, ∃ y ∈ T, Reaches H X x y) :
    ∃ P : ArcLinkage (cover H) n, ∀ i, (P.path i).start ∈ S ∧ (P.path i).finish ∈ T := by
  obtain ⟨L,hs,ht⟩ := mengersTheorem (cover H).digraph S.toFinset T.toFinset n (by
    intro X hX
    obtain ⟨x,hx,y,hy,M,rfl,rfl,ok⟩ := surv (X.image Prod.fst)
      (Finset.card_image_le.trans_lt hX)
    let D := SignedCycles.cover H (fun _ ↦ (0 : ℤ))
    have transfer {x y l} (h : Follows (cover H) x l y) : Follows D x l y := by
      induction l generalizing x with
      | nil => exact h
      | cons a l ih => exact ⟨h.1,ih h.2⟩
    let N : Walk D := ⟨M.start,M.finish,M.arcs,transfer M.follows⟩
    obtain ⟨U,a,b,c⟩ := WallAccess.dirWalk_of_walk N
    refine ⟨_,Set.mem_toFinset.mpr hx,_,Set.mem_toFinset.mpr hy,U,a,b,?_⟩
    intro z hz h
    rw [c] at hz
    exact ok z hz (Finset.mem_image.mpr ⟨z,h,rfl⟩))
  choose P s t e using fun i ↦ WallAccess.arcPath_of_dirPath (D := cover H) (L.paths i)
  refine ⟨⟨P,fun i j hn ↦ by dsimp only; rw [e,e]; exact L.disjoint hn⟩,?_⟩
  intro i
  change (P i).start ∈ S ∧ (P i).finish ∈ T
  rw [s,t]
  exact ⟨Set.mem_toFinset.mp (hs (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),
    Set.mem_toFinset.mp (ht (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

theorem zeroLabelFenceFromRootedWall_aux_prefix (M : Walk (cover H)) {i : ℕ} {x : State V}
    (h : M.verts[i]? = some x) :
    Follows (cover H) M.start (M.arcs.take i) x ∧
    Follows (cover H) x (M.arcs.drop i) M.finish := by
  rcases M with ⟨s,t,l,hl⟩
  change (s :: l.map (cover H).head)[i]? = some x at h
  change Follows (cover H) s (l.take i) x ∧ Follows (cover H) x (l.drop i) t
  induction i generalizing s l with
  | zero =>
    simp at h
    subst x
    exact ⟨rfl,hl⟩
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      obtain ⟨u,v⟩ := ih _ _ hl.2 h
      exact ⟨⟨hl.1,u⟩,v⟩

theorem zeroLabelFenceFromRootedWall_aux_segment (M : Walk (cover H)) {i j : ℕ} {x y : State V}
    (h : M.verts[i]? = some x) (k : M.verts[j]? = some y) (lt : i < j) :
    ∃ η, Segment M i j η ∧ η.start = x ∧ η.finish = y := by
  have p := (zeroLabelFenceFromRootedWall_aux_prefix M h).1
  have q := (zeroLabelFenceFromRootedWall_aux_prefix M k).1
  have eq : M.arcs.take j = M.arcs.take i ++ (M.arcs.drop i).take (j-i) := by
    rw [← List.take_add, Nat.add_sub_of_le lt.le]
  rw [eq,follows_append] at q
  obtain ⟨z,u,v⟩ := q
  have det {l : List (E × Bool)} {s x y} (a : Follows (cover H) s l x)
      (b : Follows (cover H) s l y) : x = y := by
    induction l generalizing s with
    | nil => exact (show s = x from a).symm.trans b
    | cons _ _ ih => exact ih a.2 b.2
  obtain rfl := det p u
  exact ⟨⟨_,_,_,v⟩,⟨lt,h,k,rfl⟩,rfl,rfl⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

theorem zeroLabelFenceFromRootedWall_aux_forbidden {F : Alternating Ξ r w} {O : Fence.Box} {v : V}
    (h : v ∈ forbidden F O) :
    v ∈ Prod.fst '' F.states Set.univ ∧
    ∃ a ∈ F.atoms, v ∈ a.vertices ∧ (a.src ∈ O.cells r w ∨ a.dst ∈ O.cells r w) := by
  rcases h with ⟨x,hx,rfl⟩ | ⟨d,hd,x,hx,rfl⟩
  · obtain ⟨a,ha,hu,_,h⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hx
    refine ⟨⟨x,?_,rfl⟩,a,ha,h,.inl hu⟩
    rcases hx with ⟨u,_,h⟩ | ⟨d,_,_,h⟩
    · exact .inl ⟨u,trivial,h⟩
    · exact .inr ⟨d,trivial,trivial,h⟩
  · have hm : x.1 ∈ Prod.fst '' interior (F.gap d) := ⟨x,hx,rfl⟩
    exact ⟨⟨x,.inr ⟨d,trivial,trivial,hx.1⟩,rfl⟩,
      ⟨d.src,d.dst,_⟩,⟨⟨_,hm⟩,.inr ⟨d,rfl⟩⟩,hm,hd.2.imp And.left And.right⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}
  {A : Finset (Atom V (2*Q) Q)}

theorem zeroLabelFenceFromRootedWall_aux_along {S : Set (Cell r w)} (h : zeroLabelFenceFromRootedWall_aux_safe F Y S)
    (j : Fin w) (i k : Fin r) (le : i ≤ k)
    (inside : ∀ z, i ≤ z → z ≤ k → (z,j) ∈ S) :
    Reaches H Y (F.ξ (i,j)).start (F.ξ (k,j)).start ∧
    Reaches H Y (F.ξ (i,j)).finish (F.ξ (k,j)).finish := by
  have hi := inside i le_rfl le
  have hk := inside k le le_rfl
  rcases le.eq_or_lt with eq|lt
  · subst k
    exact ⟨zeroLabelFenceFromRootedWall_aux_refl _ (h _ (.inl ⟨_,hi,List.mem_cons_self⟩)),
      zeroLabelFenceFromRootedWall_aux_refl _ (h _ (.inl ⟨_,hi,marking_aux_finish _⟩))⟩
  let a : Fin r := ⟨k.val-1,by omega⟩
  let b : Fin r := ⟨i.val+1,by omega⟩
  have ia : i ≤ a := by change i.val ≤ k.val-1; omega
  have ak : a ≤ k := Nat.sub_le ..
  have ib : i ≤ b := Nat.le_succ _
  have bk : b ≤ k := lt
  exact ⟨zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_ringSeg h j i a ia (fun z l u ↦ inside z l (u.trans ak)))
    (zeroLabelFenceFromRootedWall_aux_gap h (inside a ia ak) hk (.inr ⟨rfl,.inl (Nat.sub_add_cancel (by omega))⟩)),
    zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_gap h hi (inside b ib bk) (.inr ⟨rfl,.inl rfl⟩))
      (zeroLabelFenceFromRootedWall_aux_ringSeg h j b k bk (fun z l u ↦ inside z (ib.trans l) u))⟩

end
end GroupOptimization.DeltaModularIP
end

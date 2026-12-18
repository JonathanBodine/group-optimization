import GroupOptimization.GroupConstrainedIP.Lemmas.ObtainingACycleOfWellLinkedSets

/-!
# Transport of a level set along a chain

For a fixed cutoff, at most one path of each linkage can use each
exceptional vertex. Summing losses over disjoint clusters and disjoint
joining linkages costs at most twice the number of exceptional vertices.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Closing

open GainGraphs Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit}
  {a : ClosingSizes} (C : Closing D a) (c : ℤ)

def low (S : Finset V) := S.filter fun x ↦ C.d x ≤ c

def hits (S : Set V) := (C.X c).filter fun x ↦ x ∈ S

def joined (i : Fin a.p) : Set V := {x | ∃ L, C.P.join i = some L ∧ L.UsesVertex x}

def loss (i : Fin a.p) := (C.hits c (C.P.cluster i).part.nodes).card + (C.hits c (C.joined i)).card

theorem totalLoss : ∑ i, C.loss c i ≤ 2*a.r := by
  have bound (S : Fin a.p → Set V) (hs : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
      ∑ i, (C.hits c (S i)).card ≤ a.r := by
    have hd : ((univ : Finset (Fin a.p)) : Set (Fin a.p)).PairwiseDisjoint (fun i ↦ C.hits c (S i)) := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun _ hx hy ↦
        Set.disjoint_left.mp (hs hij) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [← card_biUnion hd]
    refine (card_le_card ?_).trans (C.order.2 c).1
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  unfold loss
  rw [sum_add_distrib,two_mul]
  refine add_le_add (bound _ C.P.apart) (bound C.joined ?_)
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨L,hL,hx⟩ ⟨M,hM,hy⟩
  exact Set.disjoint_left.mp (C.P.separate i j L M hij hL hM) hx hy

theorem along {u v : V} {l : List E} (hf : Follows D u l v)
    (hl : ∀ e ∈ l, e ∈ C.P.graph.edges)
    (hx : ∀ x ∈ u :: l.map D.head, x ∉ C.X c) :
    (C.d u ≤ c → ∀ x ∈ u :: l.map D.head, C.d x ≤ c) ∧
    (∀ x ∈ u :: l.map D.head, C.d x ≤ c → C.d v ≤ c) := by
  induction l generalizing u with
  | nil =>
    obtain rfl : u = v := hf
    simp
  | cons e l ih =>
    obtain ⟨rfl,hf⟩ := hf
    have step := (C.order.2 c).2 e (hl e (by simp))
      (hx _ (by simp)) (hx _ (by simp))
    have next := ih hf (fun a ha ↦ hl a (List.mem_cons_of_mem e ha))
      (fun x h ↦ hx x (List.mem_cons_of_mem _ h))
    constructor
    · intro hu x h
      rcases List.mem_cons.mp h with rfl | hm
      · exact hu
      exact next.1 (step hu) x hm
    · intro x h hu
      rcases List.mem_cons.mp h with rfl | hm
      · exact next.2 _ List.mem_cons_self (step hu)
      exact next.2 _ hm hu

theorem pass {m : ℕ} (L : ArcLinkage D m) (S : Set V)
    (hn : (track L).nodes ⊆ S) (he : (track L).edges ⊆ C.P.graph.edges) :
    (C.low c L.starts).card ≤ (C.low c L.ends).card + (C.hits c S).card := by
  let A := univ.filter fun i ↦ C.d (L.path i).start ≤ c
  have cover : C.low c L.starts ⊆ A.image (fun i ↦ (L.path i).start) := by
    intro x hx
    obtain ⟨hm,hx⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  choose y hy using show ∀ i ∈ A, ∃ x ∈ (L.path i).toWalk.verts,
      x ∈ C.low c L.ends ∪ C.hits c S by
    intro i hi
    by_cases h : ∀ x ∈ (L.path i).toWalk.verts, x ∉ C.X c
    · have hlow := (C.along c (L.path i).follows (fun e hm ↦ he ⟨i,hm⟩) h).1
        (mem_filter.mp hi).2 _ (finish_mem_verts (L.path i).toWalk)
      exact ⟨_,finish_mem_verts _,mem_union_left _ (mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ i),hlow⟩)⟩
    · push Not at h
      obtain ⟨x,hx,hb⟩ := h
      exact ⟨x,hx,mem_union_right _ (mem_filter.mpr ⟨hb,hn ⟨i,hx⟩⟩)⟩
  refine (card_le_card cover).trans (card_image_le.trans (le_trans ?_ (card_union_le _ _)))
  rw [← Fintype.card_coe]
  let f : A → ↥(C.low c L.ends ∪ C.hits c S) := fun i ↦
    ⟨y i i.property,(hy i i.property).2⟩
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro i j hij
  by_contra hne
  have heq : y i i.property = y j j.property := congrArg Subtype.val hij
  exact L.disjoint (fun h ↦ hne (Subtype.ext h)) (hy i i.property).1
    (heq.symm ▸ (hy j j.property).1)

theorem nextJoin (i j : Fin a.p) (h : j.val = i.val + 1) :
    ∃ L, C.P.join i = some L ∧ L.starts = (C.P.cluster i).O ∧ L.ends = (C.P.cluster j).I := by
  have hi : i.val + 1 < a.p := h ▸ j.isLt
  have eq : finRotate a.p i = j := by
    suffices ∀ n (x y : Fin n), y.val = x.val+1 → finRotate n x = y from this _ _ _ h
    rintro (_ | n) x y hy
    · exact Fin.elim0 x
    have hx : x.val < n := by omega
    exact (finRotate_of_lt hx).trans (Fin.ext hy.symm)
  obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp ((C.P.existsJoin i).mpr (.inr hi))
  obtain ⟨hs,ht⟩ := C.P.ends i L hL
  exact ⟨L,hL,hs,eq ▸ ht⟩

theorem crossJoin (i j : Fin a.p) (h : j.val = i.val + 1) :
    (C.low c (C.P.cluster i).O).card ≤
      (C.low c (C.P.cluster j).I).card + (C.hits c (C.joined i)).card := by
  obtain ⟨L,hL,hs,ht⟩ := C.nextJoin i j h
  rw [← hs,← ht]
  exact C.pass c L _ (fun _ hx ↦ ⟨L,hL,hx⟩) (fun _ he ↦ .inr ⟨i,Set.mem_univ _,L,hL,he⟩)

theorem transport (i j : Fin a.p) (h : i ≤ j) :
    (C.low c (C.P.cluster i).I).card ≤ (C.low c (C.P.cluster j).I).card + 2*a.r := by
  have step (i j : Fin a.p) (h : j.val = i.val + 1) :
      (C.low c (C.P.cluster i).I).card ≤ (C.low c (C.P.cluster j).I).card + C.loss c i := by
    let B := C.P.cluster i
    obtain ⟨L,hs,ht,hl⟩ := B.link B.I B.O (by exact Subset.rfl) (by exact Subset.rfl)
      (B.size.1.trans B.size.2.symm)
    have hh := C.pass c L _ hl.1 (fun _ he ↦ .inl ⟨i,Set.mem_univ _,hl.2 he⟩)
    rw [hs,ht] at hh
    unfold B at hh
    unfold loss
    have := C.crossJoin c i j h
    omega
  let F := fun x ↦ (C.low c (C.P.cluster x).I).card
  suffices F i ≤ F j + ∑ x ∈ Ico i j, C.loss c x from
    this.trans (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ _)).trans (C.totalLoss c)) _)
  have aux (n : ℕ) (hn : n < a.p) (hi : i.val ≤ n) :
      F i ≤ F ⟨n,hn⟩ + ∑ x ∈ Ico i (⟨n,hn⟩ : Fin a.p), C.loss c x := by
    induction n with
    | zero =>
      rw [show (⟨0,hn⟩ : Fin a.p) = i by ext; simp; omega]
      simp
    | succ n ih =>
      by_cases he : i.val = n+1
      · rw [show (⟨n+1,hn⟩ : Fin a.p) = i from Fin.ext he.symm]
        simp
      let l : Fin a.p := ⟨n,by omega⟩
      let r : Fin a.p := ⟨n+1,hn⟩
      have hs : Ico i r = insert l (Ico i l) := by
        ext x
        simp only [mem_insert,mem_Ico,Fin.ext_iff,Fin.le_def,Fin.lt_def,l,r]
        omega
      have hh : F i ≤ F l + ∑ x ∈ Ico i l, C.loss c x := ih l.isLt (by omega)
      have ht : F l ≤ F r + C.loss c l := step l r rfl
      change F i ≤ F r + ∑ x ∈ Ico i r, C.loss c x
      rw [hs,sum_insert (by simp)]
      omega
  exact aux j.val j.isLt h

theorem terminalNodes (i : Fin a.p) :
    ∀ x, x ∈ (C.P.cluster i).I ∨ x ∈ (C.P.cluster i).O →
      x ∈ (C.P.cluster i).part.nodes := by
  let B := C.P.cluster i
  obtain ⟨L,hs,ht,hl⟩ := B.link B.I B.O Subset.rfl Subset.rfl (B.size.1.trans B.size.2.symm)
  intro x h
  change x ∈ B.I ∨ x ∈ B.O at h
  rw [← hs,← ht] at h
  apply hl.1
  rcases h with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨j,start_mem_verts _⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨j,finish_mem_verts _⟩

def clean (i : Fin a.p) := ∀ x ∈ (C.P.cluster i).part.nodes, x ∉ C.X c

theorem cleanJoin (i j : Fin a.p) (h : j.val = i.val + 1)
    (hi : C.clean c i) (hj : C.clean c j) :
    (C.low c (C.P.cluster i).O).card ≤ (C.low c (C.P.cluster j).I).card := by
  have he : (C.hits c (C.joined i)).card = 0 := by
    apply card_filter_eq_zero_iff.mpr
    rintro x hx ⟨L,hL,k,hk⟩
    obtain ⟨M,hM,hs,ht⟩ := C.nextJoin i j h
    have heq : M = L := Option.some.inj (hM.symm.trans hL)
    subst M
    have hv : x = (L.path k).start ∨ x = (L.path k).finish := by
      have hl := C.short i L hL k
      rw [walk_verts_eq] at hk
      have hmap : (L.path k).arcs.map D.tail = [(L.path k).start] := by
        obtain ⟨e,he⟩ := List.length_eq_one_iff.mp hl
        have hf := (L.path k).follows
        rw [he] at hf ⊢
        simp [hf.1]
      rw [hmap] at hk
      simpa using hk
    rcases hv with rfl|rfl
    · exact hi _ (C.terminalNodes i _ (.inr (hs ▸ mem_image_of_mem _ (mem_univ k)))) hx
    · exact hj _ (C.terminalNodes j _ (.inl (ht ▸ mem_image_of_mem _ (mem_univ k)))) hx
  simpa only [he,add_zero] using C.crossJoin c i j h

theorem allOutputs (i : Fin a.p) (hi : C.clean c i)
    (h : 0 < (C.low c (C.P.cluster i).I).card) :
    (C.low c (C.P.cluster i).O).card = a.W := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨hx,hxc⟩ := mem_filter.mp hx
  refine Eq.trans ?_ (C.P.cluster i).size.2
  apply card_filter_eq_iff.mpr
  intro y hy
  obtain ⟨L,hs,ht,hl⟩ := (C.P.cluster i).link {x} {y}
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy) (by simp)
  let k : Fin ({x} : Finset V).card := ⟨0, by simp⟩
  have hs' : (L.path k).start = x := by
    have hh : (L.path k).start ∈ L.starts := mem_image_of_mem _ (mem_univ k)
    rw [hs] at hh
    exact mem_singleton.mp hh
  have ht' : (L.path k).finish = y :=
    mem_singleton.mp (ht ▸ mem_image_of_mem _ (mem_univ k))
  have hv := C.along c (L.path k).follows
    (fun e he ↦ .inl ⟨i,Set.mem_univ _,hl.2 ⟨k,he⟩⟩)
    (fun v hv ↦ hi v (hl.1 ⟨k,hv⟩))
  rw [← ht']
  exact hv.2 _ List.mem_cons_self (hs'.symm ▸ hxc)

theorem internalLevel (i : Fin a.p) (hi : C.clean c i) (x : V)
    (hx : x ∈ (C.P.cluster i).part.nodes) :
    ((C.low c (C.P.cluster i).I).card = a.W → C.d x ≤ c) ∧
    (C.d x ≤ c → 0 < (C.low c (C.P.cluster i).O).card) := by
  obtain ⟨p,⟨hs,ht,he,hv⟩,hp⟩ := C.trimmed i x hx
  have ha := C.along c p.follows (fun _ h ↦ .inl ⟨i,Set.mem_univ _,he _ h⟩)
    (fun v h ↦ hi _ (hv v h))
  constructor
  · intro h
    replace h := h.trans (C.P.cluster i).size.1.symm
    exact ha.1 (card_filter_eq_iff.mp h _ hs) x hp
  · exact fun h ↦ card_pos.mpr ⟨_,mem_filter.mpr ⟨ht,ha.2 _ hp h⟩⟩

theorem widthBound (a : ClosingSizes) : 6*a.r < a.W := by
  have hw := a.width
  have hg : 2 ≤ a.g := by rw [ClosingSizes.g,ClosingSizes.b]; omega
  let rounds := OrderedIntersections.rounds (a.u,a.v,a.w)
  have hd : 2 ≤ rounds := by
    unfold rounds OrderedIntersections.rounds
    exact (show 2 ≤ a.v+a.w by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hk : 3 ≤ a.K := by
    change 3 ≤ (a.z+3)*rounds + a.u*rounds^a.z
    exact (show 3 ≤ a.z+3 by omega).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _))
  have hpow : 4 ≤ 2^a.g := (show 4 = 2^2 by rfl).le.trans (Nat.pow_le_pow_right (by decide) hg)
  have hr : 0 < a.r := by rw [ClosingSizes.r]; omega
  have hb := Nat.mul_le_mul hpow
    ((Nat.mul_le_mul_right a.r hk).trans (le_max_right a.b _))
  rw [ClosingSizes.W]
  omega

theorem upper (s i j : Fin a.p) (hsi : s ≤ i) (h : j.val = i.val+1)
    (hs : a.W ≤ 2*(C.low c (C.P.cluster s).I).card)
    (hi : C.clean c i) (hj : C.clean c j) (x : V) (hx : x ∈ (C.P.cluster j).part.nodes) :
    C.d x ≤ c := by
  have h₀ := widthBound a
  have ht := C.transport c s i hsi
  have h₁ := C.allOutputs c i hi (by omega)
  have h₂ := C.cleanJoin c i j h hi hj
  apply (C.internalLevel c j hj x hx).1
  have h₃ : (C.low c (C.P.cluster j).I).card ≤ a.W :=
    (card_filter_le _ _).trans_eq (C.P.cluster j).size.1
  omega

theorem lower (j i l t : Fin a.p) (h : i.val = j.val+1) (h' : l.val = i.val+1) (hlt : l ≤ t)
    (ht : 2*(C.low c (C.P.cluster t).I).card < a.W)
    (hj : C.clean c j) (hi : C.clean c i) (x : V) (hx : x ∈ (C.P.cluster j).part.nodes) :
    c < C.d x := by
  by_contra! hlow
  have h₀ := widthBound a
  have h₁ := (C.internalLevel c j hj x hx).2 hlow
  have h₂ := C.cleanJoin c j i h hj hi
  have h₃ := C.allOutputs c i hi (by omega)
  have h₄ := C.crossJoin c i l h'
  have h₅ := C.transport c l t hlt
  have h₆ : (C.hits c (C.joined i)).card ≤ a.r :=
    (card_filter_le _ _).trans (C.order.2 c).1
  omega

end GroupOptimization.GroupConstrainedIP.Closing

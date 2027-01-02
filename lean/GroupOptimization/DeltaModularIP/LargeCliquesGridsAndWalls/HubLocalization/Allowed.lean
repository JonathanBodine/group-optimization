import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.HubLocalization.FoldData

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Signed

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) {n s : ℕ}

private theorem hubLocalization_aux_pinGraph {P : Set E} {q : Clique.Edge n → E} {p : Θ → Θ} {r : Fin n → Θ}
    (classes : Clique.ClassModel (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r) :
    ∃ M : CliqueModel (hubLocalization_aux_bipartite (hubLocalization_aux_T F)) n, ∀ i x,
      Sum.inl x ∈ M.branch i ↔ p x = p (r i) := by
  obtain ⟨L,full,align⟩ := Clique.classBranches _ _ _ _ _ _ _ classes (hubLocalization_aux_small F)
  obtain ⟨M,rfl⟩ := (hubLocalization_aux_full _ L).mp full
  exact ⟨M,align⟩

private theorem hubLocalization_aux_region {P : Set E} {q : Clique.Edge n → E} {p : Θ → Θ} {r : Fin n → Θ}
    (classes : Clique.ClassModel (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r)
    (M : CliqueModel (hubLocalization_aux_bipartite (hubLocalization_aux_T F)) n)
    (align : ∀ i x, Sum.inl x ∈ M.branch i ↔ p x = p (r i))
    (Y : Set Θ) (big : 5 ≤ s) (enough : s + Y.ncard ≤ n) :
    let B := geelenGerards_aux_core M (Sum.inl '' Y)
    hubLocalization_aux_robust (hubLocalization_aux_T F) (Clique.publicPart B) ∧
      ∃ (a : Fin s ↪o Fin n) (v : Fin s → Θ),
        Clique.Region (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (q ∘ Clique.onEdges a) p v Y B ∧
        ∀ i, Sum.inl (v i) ∈ M.branch (a i) := by
  intro B
  obtain ⟨block,a,C,trim⟩ := geelenGerards_aux_trim M (X := Sum.inl '' Y)
    (m := s) (by omega) ((Nat.add_le_add_left Set.ncard_image_le s).trans enough)
  have inside : B ⊆ Clique.retained Y := fun _ h ↦ Set.disjoint_left.mp block.1 h
  have closed : Signed.Closed (Clique.stars (hubLocalization_aux_T F)) (Clique.retained Y) B := by
    rw [← hubLocalization_aux_starEq]
    exact geelenGerards_aux_closed M
  have avoid (i) (x) (h : p x = p (r (a i))) : x ∉ Y := fun hx ↦
    Set.disjoint_left.mp (trim i).1 ((align _ _).mpr h) ⟨_,hx,rfl⟩
  have ord (i x) : Sum.inl x ∈ C.branch i ↔ x ∈ Clique.publicPart B ∧ p x = p (r (a i)) := by
    rw [(trim i).2,Set.mem_inter_iff,align,and_comm]
    rfl
  have full := (hubLocalization_aux_full _ C.branch).mpr ⟨C,rfl⟩
  have sub (i) : C.branch i ⊆ B := by rw [(trim i).2]; exact Set.inter_subset_right
  choose v mem using Clique.touchesOrdinary _ _ (hubLocalization_aux_small F) big full
  have eq (i) := ((ord i _).mp (mem i)).2
  refine ⟨hubLocalization_aux_incidence _ _ ?_,a,v,⟨classes.reselect a v eq,inside,closed,?_,
    fun i ↦ ((ord i _).mp (mem i)).1,C.branch,full,sub,?_⟩,fun i ↦ (align _ _).mpr (eq i)⟩
  · intro Z one
    rw [← hubLocalization_aux_starEq]
    have few := Set.ncard_le_one_iff_subsingleton.mpr one
    have size : 3 ≤ B.ncard := block.2.1.1
    exact ((geelenGerards_aux_conn _).mp (geelenGerards_aux_puncture M Z few
      (Set.sdiff_nonempty_of_ncard_lt_ncard (few.trans_lt ((by decide : 1 < 3).trans_le size))))).2
  · exact fun i x h ↦ avoid i x (h.trans (eq i))
  intro i x
  rw [eq]
  exact ord i x

end

section

open Shared.Signed

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) {n s : ℕ}

private theorem hubLocalization_aux_suppress [Nonempty Θ] (L : Fin n → Set (Θ ⊕ E))
    (full : Full (Clique.stars (hubLocalization_aux_T F)) L) (ordinary : ∀ i, ∃ v, Sum.inl v ∈ L i) :
    ∃ M : CliqueModel F.adjacency n, ∀ i v, Sum.inl v ∈ M.branch i ↔ Sum.inl v ∈ L i := by
  let φ : Θ ⊕ F.C ↪ Θ ⊕ E := (Embedding.refl Θ).sumMap (hubLocalization_aux_index F)
  have owner i j (h : Sum.inr j ∈ L i) : ∃ v ∈ hubLocalization_aux_T F j, Sum.inl v ∈ L i := by
    obtain ⟨u,hu⟩ := ordinary i
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 i _ h _ hu
    obtain ⟨x,hx,mem⟩ := Clique.Interior.contact path Sum.inr_ne_inl
    exact ⟨x,hx,sub mem⟩
  have sub (i) : L i ⊆ Set.range φ := by
    rintro (u|j) h
    · exact ⟨.inl u,rfl⟩
    obtain ⟨v,hv,_⟩ := owner i j h
    obtain ⟨c,rfl⟩ := hubLocalization_aux_origin F ⟨v,hv⟩
    exact ⟨.inr c,rfl⟩
  let K i := φ ⁻¹' L i
  have ok : Full (Clique.stars F.T) K := by
    refine hubLocalization_aux_pull φ full sub ?_
    rintro (x|x) (y|y) b edge
    · exact False.elim edge
    · exact ⟨(hubLocalization_aux_atCell F y).le edge.1,trivial⟩
    · exact ⟨(hubLocalization_aux_atCell F x).le edge.1,trivial⟩
    exact False.elim edge
  have own (i c) (h : Sum.inr c ∈ K i) : ∃ u ∈ F.T c, Sum.inl u ∈ K i := by
    obtain ⟨v,hv,mem⟩ := owner i (hubLocalization_aux_index F c) h
    exact ⟨v,(hubLocalization_aux_atCell F c).le hv,mem⟩
  exact gainBalancingAtLargeCliqueModel_aux_suppress F.T (gainBalancingAtLargeCliqueModel_aux_small F) K ok own

private theorem hubLocalization_aux_inside (M : CliqueModel F.adjacency n) {Y R : Set Θ}
    (strong : hubLocalization_aux_robust (hubLocalization_aux_T F) R) (away : Disjoint R Y)
    (a : Fin s ↪o Fin n) (big : 2 ≤ s)
    (hit : ∀ i, Disjoint (M.branch (a i)) (Sum.inl '' Y) ∧
      ∃ v ∈ R, Sum.inl v ∈ M.branch (a i)) :
    Sum.inl '' R ⊆ geelenGerards_aux_core M (Sum.inl '' Y) := by
  rintro _ ⟨v,hv,rfl⟩ Z few out
  have clean : ∃ i, Disjoint (M.branch (a i)) Z := by
    by_contra! h
    have bound := Signed.touched (M.branch ∘ a) (fun _ _ e ↦ M.disjoint (a.injective.ne e)) Z
    have eq : {i | ¬ Disjoint ((M.branch ∘ a) i) Z} = Set.univ := Set.eq_univ_of_forall h
    rw [eq,Set.ncard_univ,Nat.card_fin] at bound
    omega
  obtain ⟨i,clean⟩ := clean
  obtain ⟨dis,u,hu,mem⟩ := hit i
  let S : Set Θ := Sum.inl ⁻¹' Z
  let D : Set E := (fun c : {c // (F.T c).ncard = 3} ↦ hubLocalization_aux_index F c.val) '' (Sum.inr ⁻¹' Z)
  have ss := Set.ncard_le_one_iff_subsingleton.mp few
  have left : S.Subsingleton := fun _ h _ h' ↦ Sum.inl.inj (ss h h')
  have right : D.Subsingleton := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [Sum.inr.inj (ss hx hy)]
  have excl : S.Nonempty → D = ∅ := by
    rintro ⟨x,hx⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact Sum.inl_ne_inr (ss hx hy)
  let A := (Sum.inl '' Y ∪ Z)ᶜ
  let G := geelenGerards_aux_plain F.adjacency
  have keep (x : R) (h : x.val ∉ S) : Sum.inl x.val ∈ A := by
    rintro (⟨y,hy,e⟩|z)
    · exact Set.disjoint_left.mp away x.property (Sum.inl.inj e ▸ hy)
    exact h z
  refine ⟨a i,dis.union_right clean,.inl u,mem,?_⟩
  refine strong S D left right excl (fun w ↦ Joined G A (.inl v) (.inl w.val))
    ?_ ⟨v,hv⟩ ⟨u,hu⟩ out (Set.disjoint_left.mp clean mem) (Signed.Joined.refl (keep ⟨v,hv⟩ out))
  intro j oj x y _ oy tx ty path
  obtain ⟨c,rfl⟩ := hubLocalization_aux_origin F ⟨_,tx⟩
  rw [hubLocalization_aux_atCell] at tx ty
  by_cases star : (F.T c).ncard = 3
  · let b : {c // (F.T c).ncard = 3} := ⟨c,star⟩
    have live : Sum.inr b ∈ A := by
      rintro (⟨_,_,e⟩|h)
      · exact Sum.inl_ne_inr e
      exact oj ⟨b,h,rfl⟩
    have a : F.adjacency.Adj (.inl x.val) (.inr b) := ⟨by simp,.inr tx⟩
    have e : F.adjacency.Adj (.inr b) (.inl y.val) := ⟨by simp,.inl ty⟩
    exact (path.extend (b := 0) a live).extend (b := 0) e (keep y oy)
  by_cases eq : x.val = y.val
  · rw [← eq]
    exact path
  have pair : ({x.val,y.val} : Set Θ) ⊆ F.T c :=
    Set.insert_subset tx (Set.singleton_subset_iff.mpr ty)
  have e := Set.eq_of_subset_of_ncard_le pair (by
    rw [Set.ncard_pair eq]; have := gainBalancingAtLargeCliqueModel_aux_small F c; omega)
  have adj : F.adjacency.Adj (.inl x.val) (.inl y.val) := ⟨by simp [eq],.inl ⟨c,e.symm⟩⟩
  exact path.extend (b := 0) adj (keep y oy)

end

section

open Shared.Terminal Shared.Signed

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) {n : ℕ}

private theorem hubLocalization_aux_traverse (M : CliqueModel F.adjacency n) (Y : Set Θ)
    {x} (el : Pair.Elementary (gainBalancingAtLargeCliqueModel_aux_domain F) x) {u v}
    (hu : Sum.inl u ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (hv : Sum.inl v ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (ne : u ≠ v) (eq : gainBalancingAtLargeCliqueModel_aux_public F x = Relations.pair u v) :
    F.Traverses (geelenGerards_aux_core M (Sum.inl '' Y))
      (Finset.univ.filter (fun i ↦ x i ≠ 0)) := by
  obtain ⟨i,sub⟩ := el.one_cell (hubLocalization_aux_frame F).2.1
  obtain ⟨left,right⟩ := Clique.Branches.contact_pair el.1 sub eq ne
  obtain ⟨c,rfl⟩ := hubLocalization_aux_origin F (i := i) ⟨_,left⟩
  change u ∈ hubLocalization_aux_T F (hubLocalization_aux_index F c) at left
  change v ∈ hubLocalization_aux_T F (hubLocalization_aux_index F c) at right
  rw [hubLocalization_aux_atCell] at left right
  rw [hubLocalization_aux_fiber] at sub
  let S := Finset.univ.filter (fun e ↦ x e ≠ 0)
  have iff (e) : e ∈ S ↔ e ∈ support x := by simp [S]
  have zero : (combination F.F.column x).2 = 0 := el.1
  rw [largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum] at zero
  have dep : Dependency F.F.cell F.priv c S := ⟨fun e he ↦ sub ((iff e).mp he),zero⟩
  refine ⟨c,u,v,⟨dep,?_,?_⟩,ne,?_,hu,hv,?_⟩
  · obtain ⟨e,h⟩ := Function.ne_iff.mp el.2.1
    exact ⟨e,(iff e).mpr h⟩
  · intro T ht h d
    let y := (T : Set E).indicator (1 : E → 𝔽₂)
    have sy : support y = (T : Set E) := by ext; simp [y]
    have my : y ∈ gainBalancingAtLargeCliqueModel_aux_domain F := by
      change (combination F.F.column y).2 = 0
      rw [largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum]
      simpa [y,Set.indicator,Frame.priv] using d.2
    obtain ⟨e,he⟩ := h
    have ny : y ≠ 0 := fun eq ↦ by simpa [y,Set.indicator,he] using congrFun eq e
    have rev := el.2.2 y my ny (by rw [sy]; exact fun i h ↦ (iff i).mp (ht.1 h))
    rw [sy] at rev
    exact ht.2 fun i hi ↦ rev ((iff i).mp hi)
  · exact (congrArg Prod.fst (largeCliquesForceGraphicFrame_aux_value F.F.column x).symm).trans eq
  intro star
  let b : {c // (F.T c).ncard = 3} := ⟨c,star⟩
  let G := geelenGerards_aux_plain F.adjacency
  have l : G.adj (.inl u) (.inr b) 0 := ⟨by simp,.inr left⟩
  have r : G.adj (.inr b) (.inl v) 0 := ⟨by simp,.inl right⟩
  have path := Signed.Path.step l (by simp [ne]) (Signed.Path.edge r)
  have away := geelenGerards_aux_away M (X := Sum.inl '' Y)
  have keep : Sum.inr b ∈ (Sum.inl '' Y : Set (Nodes F.T))ᶜ := by simp
  exact geelenGerards_aux_closed M _ hu _ hv _ _ path
    (Set.insert_subset (Set.disjoint_left.mp away hu)
      (Set.insert_subset keep (Set.singleton_subset_iff.mpr (Set.disjoint_left.mp away hv)))) (by simp [b])

private theorem hubLocalization_aux_clear {k : ℕ} (η : E → Cliques.Bits k) (con : F.Connected)
    (M : CliqueModel F.adjacency n) {Y R : Set Θ}
    (sub : Sum.inl '' R ⊆ geelenGerards_aux_core M (Sum.inl '' Y))
    (zero : ∀ S, F.Traverses (geelenGerards_aux_core M (Sum.inl '' Y)) S → ∑ e ∈ S, η e = 0) :
    Clique.Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η) R := by
  let A := gainBalancingAtLargeCliqueModel_aux_domain F
  let t := hubLocalization_aux_name F
  let f := gainBalancingAtLargeCliqueModel_aux_public F
  let g := combination η
  have through (i) (u) (hu : u ∈ R) (v) (hv : v ∈ R) (ne : u ≠ v)
      (x) (el : Pair.Elementary (Clique.privateSpace A t i) x) (eq : f x = Relations.pair u v) :
      g x = 0 := (largeCliquesForceGraphicFrame_aux_value η x).trans (zero _ (hubLocalization_aux_traverse F M Y (Pair.elementary_of_onSet el)
        (sub ⟨_,hu,rfl⟩) (sub ⟨_,hv,rfl⟩) ne eq))
  refine ⟨through,?_⟩
  intro i hit inside
  let W := Clique.privateSpace A t i
  have live (x) (el : Pair.Elementary W x) (ne : f x ≠ 0) : g x = 0 := by
    obtain ⟨hx,loc⟩ := Pair.mem_onSet.mp el.1
    obtain ⟨u,v,uv,eq⟩ := Clique.Pins.local_pair (hubLocalization_aux_frame F).2 hx loc ne
    obtain ⟨hu,hv⟩ := Clique.Branches.contact_pair hx loc eq uv
    exact through i u (inside hu) v (inside hv) uv x el eq
  suffices W ≤ LinearMap.ker g from fun _ h ↦ this h
  refine (Relations.span_elementary _).trans (Submodule.span_le.mpr ?_)
  intro x hx
  have el : Pair.Elementary W x := hx
  change g x = 0
  by_cases h : f x = 0
  · obtain ⟨c,rfl⟩ := hubLocalization_aux_origin F hit
    obtain ⟨u,_,⟨z,hz,rfl⟩,nz⟩ := hit
    let q := (LinearMap.proj u).comp f
    have component : Clique.Component A (t ⁻¹' {hubLocalization_aux_index F c}) := by
      rw [show t = hubLocalization_aux_name F from rfl,hubLocalization_aux_fiber]
      exact hubLocalization_aux_connected F con c
    obtain ⟨y,cross,ny⟩ := Clique.growWord _ _ component x el q (congrFun h u) ⟨z,hz,nz⟩
    let P := Pair.onSet W (support x ∪ support y)
    have px : x ∈ P := Pair.mem_onSet.mpr ⟨el.1,Set.subset_union_left⟩
    have py : y ∈ P := Pair.mem_onSet.mpr ⟨cross.1,Set.subset_union_right⟩
    have all := (Clique.wordPlane _ _ _ el cross).2
    have a : f y ≠ 0 := fun e ↦ ny (congrFun e u)
    have b : f (x+y) ≠ 0 := by rw [map_add,h,zero_add]; exact a
    have first := live y (all y py (fun e ↦ a (by rw [e,map_zero]))) a
    have last := live (x+y) (all _ (P.add_mem px py) (fun e ↦ b (by rw [e,map_zero]))) b
    rwa [map_add,first,add_zero] at last
  exact live x el h

end

section

open Shared.Signed Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) {n m k : ℕ}

omit [Fintype E] in
private theorem hubLocalization_aux_blockEq (M : CliqueModel F.adjacency m) {J : Set (Nodes F.T)} {Y : Set Θ}
    (h : BlockAfter F.adjacency (Sum.inl '' Y) J) (sub : ∀ i, M.branch i ⊆ J)
    (size : 3 + Y.ncard ≤ m) : geelenGerards_aux_core M (Sum.inl '' Y) = J := by
  let X := (Sum.inl '' Y : Set (Nodes F.T))
  have clean i : Disjoint (M.branch i) X := h.1.mono_left (sub i)
  have bound : X.ncard ≤ Y.ncard := Set.ncard_image_le
  have block := (geelenGerards_aux_trim M (m := 3) (X := X) le_rfl (by omega)).1
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := fun e ↦ by have := congrArg Fin.val e; simp [i,j] at this
  obtain ⟨u,hu,v,hv,edge⟩ := M.adjacent ne
  have l := geelenGerards_aux_inCore M (clean _) (clean _) ne hu hv edge
  have r := geelenGerards_aux_inCore M (clean _) (clean _) ne.symm hv hu edge.symm
  exact h.2.2 _ (geelenGerards_aux_contained M h.1 h.2.1 ⟨sub _ hu,l⟩ ⟨sub _ hv,r⟩ edge.ne)
    block.1 block.2.1

private def hubLocalization_aux_induce {U : Type} {G : SimpleGraph U} (M : CliqueModel G m)
    (a : Fin n ↪o Fin m) : CliqueModel G n :=
  ⟨M.branch ∘ a,fun _ _ h ↦ M.disjoint (a.injective.ne h),fun _ ↦ M.connected _,
    fun _ _ h ↦ M.adjacent (a.injective.ne h)⟩

private theorem hubLocalization_aux_initial {P : Set E} {Y : Set Θ}
    {J : Set (Nodes F.T)} (M : CliqueModel F.adjacency m)
    (block : BlockAfter F.adjacency (Sum.inl '' Y) J) (sub : ∀ i, M.branch i ⊆ J)
    (η : E → Cliques.Bits k) (con : F.Connected)
    (zero : ∀ S, F.Traverses J S → ∑ e ∈ S, η e = 0)
    {q : Clique.Edge n → E} {p : Θ → Θ} {r : Fin n → Θ}
    (cls : Clique.ClassModel (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r)
    (a : Fin n ↪o Fin m) (meet : ∀ i, Sum.inl (r i) ∈ M.branch (a i))
    (avoid : ∀ i x, p x = p (r i) → x ∉ Y)
    (big : 2 * (Y.ncard+1) + 5 ≤ n) (size : 3 + Y.ncard ≤ m) :
    ∃ N : CliqueModel (hubLocalization_aux_bipartite (hubLocalization_aux_T F)) n,
      (∀ i x, Sum.inl x ∈ N.branch i ↔ p x = p (r i)) ∧
      Clique.Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η)
        (Clique.publicPart (geelenGerards_aux_core N (Sum.inl '' Y))) := by
  obtain ⟨N,align⟩ := hubLocalization_aux_pinGraph F cls
  let B := geelenGerards_aux_core N (Sum.inl '' Y)
  let R := Clique.publicPart B
  obtain ⟨rob,b,v,reg,lands⟩ := hubLocalization_aux_region F cls N align Y (s := 5) le_rfl (by omega)
  let _ : Nonempty Θ := ⟨v 0⟩
  obtain ⟨L,eq⟩ := hubLocalization_aux_suppress F N.branch ((hubLocalization_aux_full _ _).mpr ⟨N,rfl⟩)
    (fun i ↦ ⟨_,(align _ _).mpr rfl⟩)
  have crosses i : (L.branch i ∩ M.branch (a i)).Nonempty :=
    ⟨_,(eq _ _).mpr ((align _ _).mpr rfl),meet i⟩
  have compare := gainBalancingAtLargeCliqueModel_aux_compare M L a.toEmbedding crosses (Sum.inl '' Y) (by
    have h : (Sum.inl '' Y : Set (Nodes F.T)).ncard ≤ Y.ncard := Set.ncard_image_le
    omega)
  have live : Disjoint R Y :=
    Set.disjoint_left.mpr fun x hx hy ↦ reg.inside hx ⟨x,hy,rfl⟩
  have inside : Sum.inl '' R ⊆ geelenGerards_aux_core L (Sum.inl '' Y) := by
    refine hubLocalization_aux_inside F L rob live b (by decide) ?_
    intro i
    refine ⟨Set.disjoint_left.mpr ?_,v i,reg.reps i,(eq _ _).mpr (lands i)⟩
    rintro _ h ⟨x,hx,rfl⟩
    exact avoid _ _ ((align _ _).mp ((eq _ _).mp h)) hx
  rw [← compare] at inside
  rw [← hubLocalization_aux_blockEq F M block sub size] at zero
  exact ⟨N,align,hubLocalization_aux_clear F η con M inside zero⟩

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ]

private theorem hubLocalization_aux_realize (X : BinarySpace E) (t : E → E)
    (f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) (cells : Pair.Cells X t f)
    (pieces : Clique.Pieces X t) (even : ∀ e, ∑ u, f (hubLocalization_aux_unit e) u = 0) :
    ∃ Z : Frame E Θ, Z.Connected ∧ gainBalancingAtLargeCliqueModel_aux_domain Z = X ∧ gainBalancingAtLargeCliqueModel_aux_public Z = f ∧
      (hubLocalization_aux_T Z = Clique.boundary X (hubLocalization_aux_name Z) f) ∧
      (∀ e j, hubLocalization_aux_name Z e = hubLocalization_aux_name Z j ↔ t e = t j) := by
  let p := Set.rangeFactorization t
  have split : Clique.Independent X p := by
    intro A x hx
    have eq : p ⁻¹' A = t ⁻¹' (Subtype.val '' A) := by
      ext e
      exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨j,hj,h⟩ ↦ show p e ∈ A from
        (show j = p e from Subtype.ext h) ▸ hj⟩
    rw [eq]
    exact pieces.1 _ x hx
  have fiber (j : Set.range t) : p ⁻¹' {j} = t ⁻¹' {j.val} := by
    ext e
    exact Subtype.ext_iff
  let m := f.prod (hubLocalization_aux_privateMap X p)
  let F : GraphicFrame E Θ (Set.range t) :=
    ⟨p,Set.rangeFactorization_surjective,fun _ ↦ finrank 𝔽₂ ((E → 𝔽₂) ⧸ X),
      fun e ↦ m (hubLocalization_aux_unit e),even,hubLocalization_aux_privateCell X p⟩
  have small : F.SmallCells := by
    intro j
    obtain ⟨U,size,sub⟩ := cells.2.2 j.val
    rw [Nat.card_coe_set_eq] at size
    refine ⟨U,size,?_⟩
    intro S loc zero
    change (∑ e ∈ S, m (hubLocalization_aux_unit e)).2 = 0 at zero
    change support (∑ e ∈ S, m (hubLocalization_aux_unit e)).1 ⊆ U
    rw [hubLocalization_aux_sumWord] at zero ⊢
    apply sub
    · rw [← hubLocalization_aux_privateKer split]
      exact zero
    rw [← fiber]
    exact fun e he ↦ loc e (Set.support_indicator_subset he)
  let Z : Frame E Θ := { C := Set.range t, F := F, small := small }
  have eq : combination Z.F.column = m := hubLocalization_aux_columnMap m
  have dom : gainBalancingAtLargeCliqueModel_aux_domain Z = X := by
    rw [gainBalancingAtLargeCliqueModel_aux_domain,eq]
    exact hubLocalization_aux_privateKer split
  have pub : gainBalancingAtLargeCliqueModel_aux_public Z = f := by rw [gainBalancingAtLargeCliqueModel_aux_public,eq]; rfl
  refine ⟨Z,?_,dom,pub,by rw [hubLocalization_aux_T,dom,pub],?_⟩
  · apply hubLocalization_aux_connectedParts p (hubLocalization_aux_privateMap X p)
    rintro ⟨_,e,rfl⟩
    rw [fiber,hubLocalization_aux_privateKer split]
    exact pieces.2 e
  intro e j
  exact (hubLocalization_aux_index Z).injective.eq_iff.trans Subtype.ext_iff

private theorem hubLocalization_aux_dualMask (V : BinarySpace E) (S : Set E) (z) :
    z ∈ Binary.dual (V.map (Device.keep S)) ↔ Device.keep S z ∈ Binary.dual V := by
  have eq (x) : Device.keep S x ⬝ᵥ z = x ⬝ᵥ Device.keep S z := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [Device.keep,h]
  constructor
  · exact fun hz x hx ↦ (eq x).symm.trans (Binary.mem_dual.mp hz _ ⟨x,hx,rfl⟩)
  intro hz
  apply Binary.mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (eq x).trans (Binary.mem_dual.mp hz x hx)

private theorem hubLocalization_aux_relations {D : Type} [AddCommGroup D] [Module 𝔽₂ D]
    (x : E → D) (V : BinarySpace E) (K : Submodule 𝔽₂ D) (pres : RepresentsMod x K V) (z) :
    z ∈ Binary.dual V ↔ combination x z ∈ K := by
  have eq : V = gainBalancingAtLargeCliqueModel_aux_rows (K.mkQ ∘ x) := by
    ext v
    rw [pres,gainBalancingAtLargeCliqueModel_aux_mem]
    constructor
    · rintro ⟨a,ha,reads⟩
      exact ⟨K.liftQ a ha,reads⟩
    rintro ⟨a,reads⟩
    refine ⟨a.comp K.mkQ,?_,reads⟩
    intro y hy
    rw [LinearMap.mem_ker,LinearMap.comp_apply,
      show K.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy,map_zero]
  rw [eq,gainBalancingAtLargeCliqueModel_aux_dual,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,← Submodule.Quotient.mk_eq_zero K,
    ← Submodule.mkQ_apply,map_sum]
  rfl

private theorem hubLocalization_aux_masked {k d : ℕ} (F Z : Frame E Θ) (η γ : E → Cliques.Bits k)
    (V : BinarySpace E) (S : Set E) (old : F.Gained V η d)
    (same : ∀ x, combination Z.F.column x = 0 ↔
      combination F.F.column (Device.keep S x) = 0)
    (gain : ∀ x, combination γ x = combination η (Device.keep S x)) :
    Z.Gained (V.map (Device.keep S)) γ d := by
  obtain ⟨K,size,_,pure,rep⟩ := old
  let l (e) := (F.F.column e,η e)
  let r (e) := (Z.F.column e,γ e)
  let U := gainBalancingAtLargeCliqueModel_aux_rows l
  let W := V.map (Device.keep S)
  let X := gainBalancingAtLargeCliqueModel_aux_rows r
  have left (x) : combination l x = (combination F.F.column x,combination η x) := by
    simp only [largeCliquesForceGraphicFrame_aux_value,l,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,true_and]
  have right (x) : combination r x = (combination Z.F.column x,combination γ x) := by
    simp only [largeCliquesForceGraphicFrame_aux_value,r,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,true_and]
  have eq : X = U.map (Device.keep S) := by
    apply le_antisymm <;> apply (Binary.dual_le_dual_iff _ _).mp
    all_goals
      intro z h
      simp only [X,U,hubLocalization_aux_dualMask,gainBalancingAtLargeCliqueModel_aux_dual,LinearMap.mem_ker,left,right,gain,
        Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,same] at h ⊢
      exact h
  obtain ⟨sub,rank⟩ := hubLocalization_aux_codim l V K rep
  have le := (Binary.dual_le_dual_iff _ _).mp sub
  have near : Binary.distance V U ≤ d := by
    rw [Binary.distance_comm,← Binary.distance_dual,Binary.distance_of_le sub]
    exact (Nat.sub_le_iff_le_add.mpr (rank.trans_eq (add_comm _ _))).trans size
  have incl : W ≤ X := (Submodule.map_mono le).trans eq.ge
  have cost : Binary.distance W X ≤ d := by
    rw [eq]
    exact (Binary.distance_map_le V U _).trans near
  refine ⟨(Binary.dual W).map (combination r),?_,?_,?_,gainBalancingAtLargeCliqueModel_aux_mod _ _ incl⟩
  · rw [Binary.distance_comm,← Binary.distance_dual,
      Binary.distance_of_le (Binary.dual_antitone incl)] at cost
    have dim := Binary.finrank_map_add_finrank_inf_ker (Binary.dual W) (combination r)
    have ker : LinearMap.ker (combination r) = Binary.dual X := (gainBalancingAtLargeCliqueModel_aux_dual r).symm
    rw [ker,inf_eq_right.mpr (Binary.dual_antitone incl)] at dim
    have bound : finrank 𝔽₂ ((Binary.dual W).map (combination r)) ≤ d := by omega
    exact bound
  · rintro _ ⟨z,_,rfl⟩
    rw [combination,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rintro a ⟨z,hz,read⟩
  change combination r z = (0,a) at read
  rw [right,gain] at read
  obtain ⟨zero,value⟩ := Prod.mk.inj read
  have mem := (hubLocalization_aux_relations l V K rep _).mp ((hubLocalization_aux_dualMask V S z).mp hz)
  rw [left,(same z).mp zero,value] at mem
  exact pure a mem

end

section

open Shared.Clique Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) (R O : Set Θ)

private def hubLocalization_aux_active := {e | (inners (hubLocalization_aux_T F) R (hubLocalization_aux_name F e)).Nonempty}

private abbrev hubLocalization_aux_slice := Device.keep (hubLocalization_aux_active F R)

private abbrev hubLocalization_aux_foldSpace := fold (gainBalancingAtLargeCliqueModel_aux_domain F) (gainBalancingAtLargeCliqueModel_aux_public F) O

private abbrev hubLocalization_aux_mixed := (hubLocalization_aux_foldSpace F O).comap (hubLocalization_aux_slice F R)

private theorem hubLocalization_aux_keep {i} (live : (inners (hubLocalization_aux_T F) R i).Nonempty)
    (x : E → 𝔽₂) (sub : support x ⊆ hubLocalization_aux_name F ⁻¹' {i}) : hubLocalization_aux_slice F R x = x := by
  apply Set.indicator_eq_self.mpr
  intro e he
  change (inners (hubLocalization_aux_T F) R (hubLocalization_aux_name F e)).Nonempty
  rw [show hubLocalization_aux_name F e = i from sub he]
  exact live

private theorem hubLocalization_aux_single {i} (live : (inners (hubLocalization_aux_T F) R i).Nonempty) :
    privateSpace (hubLocalization_aux_mixed F R O) (hubLocalization_aux_name F) i = privateSpace (hubLocalization_aux_foldSpace F O) (hubLocalization_aux_name F) i := by
  ext x
  change x ∈ Pair.onSet _ _ ↔ x ∈ Pair.onSet _ _
  rw [Pair.mem_onSet,Pair.mem_onSet,Submodule.mem_comap]
  exact and_congr_left fun h ↦ by rw [hubLocalization_aux_keep F R live x h]

private theorem hubLocalization_aux_separate (sep : SeparateEnds (hubLocalization_aux_T F) R O)
    (x) (hx : x ∈ hubLocalization_aux_foldSpace F O) (sub : support x ⊆ hubLocalization_aux_active F R) (i : E) :
    hubLocalization_aux_block (hubLocalization_aux_name F) i x ∈ hubLocalization_aux_foldSpace F O := by
  let w := fun i ↦ hubLocalization_aux_block (hubLocalization_aux_name F) i x
  have total : ∑ i, w i = x := hubLocalization_aux_assemble _ _
  have localMem (j) : w j ∈ privateSpace (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) j :=
    Pair.mem_onSet.mpr ⟨(hubLocalization_aux_frame F).2.1 {j} _ hx.1,Set.support_indicator_subset⟩
  have active (j v) (hit : gainBalancingAtLargeCliqueModel_aux_public F (w j) v ≠ 0) :
      (inners (hubLocalization_aux_T F) R j).Nonempty ∧ v ∈ hubLocalization_aux_T F j := by
    have nz : w j ≠ 0 := fun e ↦ hit (by rw [e,map_zero]; rfl)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nz
    have mem : hubLocalization_aux_name F e = j := (Pair.mem_onSet.mp (localMem j)).2 he
    have h : x e ≠ 0 := fun hz ↦ he ((Set.indicator_of_mem
      (show e ∈ hubLocalization_aux_name F ⁻¹' {j} from mem) x).trans hz)
    subst j
    exact ⟨sub h,_,⟨w (hubLocalization_aux_name F e),localMem _,rfl⟩,hit⟩
  refine ⟨(localMem i).1,LinearMap.mem_ker.mpr ?_⟩
  funext v
  change gainBalancingAtLargeCliqueModel_aux_public F (w i) v.val = 0
  by_contra hit
  obtain ⟨ai,vi⟩ := active i _ hit
  have zero : gainBalancingAtLargeCliqueModel_aux_public F x v.val = 0 := congrFun (LinearMap.mem_ker.mp hx.2) v
  rw [← total,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at zero
  · exact hit zero
  intro j _ ne
  by_contra bad
  obtain ⟨aj,vj⟩ := active j _ bad
  exact ne (sep j i aj ai _ v.property vj vi)

private theorem hubLocalization_aux_mixCells (sep : SeparateEnds (hubLocalization_aux_T F) R O) :
    Pair.Cells (hubLocalization_aux_mixed F R O) (hubLocalization_aux_name F) ((gainBalancingAtLargeCliqueModel_aux_public F).comp (hubLocalization_aux_slice F R)) := by
  have cells := (hubLocalization_aux_frame F).2
  refine ⟨?_,fun x hx ↦ cells.2.1 _ (Submodule.mem_comap.mp hx).1,?_⟩
  · intro S x hx
    let y := hubLocalization_aux_slice F R x
    have mem : y ∈ hubLocalization_aux_foldSpace F O := hx
    have supp : support y ⊆ hubLocalization_aux_active F R := Set.support_indicator_subset
    have eq : hubLocalization_aux_slice F R ((hubLocalization_aux_name F ⁻¹' S).indicator x) =
        ∑ i with i ∈ S, hubLocalization_aux_block (hubLocalization_aux_name F) i y := by
      ext e
      rw [Finset.sum_apply,Finset.sum_filter,Finset.sum_eq_single (hubLocalization_aux_name F e)]
      · by_cases l : e ∈ hubLocalization_aux_active F R <;>
          simp [y,hubLocalization_aux_slice,hubLocalization_aux_blockEntry,Device.keep,Set.indicator,l]
      · intro i _ ne
        change i ≠ hubLocalization_aux_index F (F.F.cell e) at ne
        simp [hubLocalization_aux_blockEntry,ne.symm]
      simp
    exact Submodule.mem_comap.mpr (eq.symm ▸
      (hubLocalization_aux_foldSpace F O).sum_mem fun i _ ↦ hubLocalization_aux_separate F R O sep y mem supp i)
  intro i
  obtain ⟨U,small,sub⟩ := cells.2.2 i
  refine ⟨U,small,fun x hx h ↦ sub _ (Submodule.mem_comap.mp hx).1 ?_⟩
  intro e he
  exact h (fun eq ↦ he ((Set.indicator_of_mem (Set.support_indicator_subset he) x).trans eq))

end

section

open Shared.Clique Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ) (R O : Set Θ)

private theorem hubLocalization_aux_build {k d : ℕ} (η : E → Cliques.Bits k) (V : BinarySpace E)
    (rep : F.Gained V η d) (sep : SeparateEnds (hubLocalization_aux_T F) R O) :
    ∃ (Z : Frame E Θ) (γ : E → Cliques.Bits k),
      Z.Connected ∧ Z.Gained (V.map (hubLocalization_aux_slice F R)) γ d ∧
      gainBalancingAtLargeCliqueModel_aux_domain Z = hubLocalization_aux_mixed F R O ∧ gainBalancingAtLargeCliqueModel_aux_public Z = (gainBalancingAtLargeCliqueModel_aux_public F).comp (hubLocalization_aux_slice F R) ∧
      (∀ x, combination γ x = combination η (hubLocalization_aux_slice F R x)) ∧
      Refines (hubLocalization_aux_name Z) (hubLocalization_aux_name F) := by
  let m := hubLocalization_aux_slice F R
  let f := (gainBalancingAtLargeCliqueModel_aux_public F).comp m
  let g := (combination η).comp m
  let γ e := g (hubLocalization_aux_unit e)
  obtain ⟨t,ref,cells,parts⟩ := refineComponents _ _ _ (hubLocalization_aux_mixCells F R O sep)
  have even (e) : ∑ u, f (hubLocalization_aux_unit e) u = 0 := by
    by_cases h : e ∈ hubLocalization_aux_active F R
    · have id : m (hubLocalization_aux_unit e) = hubLocalization_aux_unit e := by
        apply Set.indicator_eq_self.mpr
        simpa [hubLocalization_aux_unit] using h
      change ∑ u, gainBalancingAtLargeCliqueModel_aux_public F (m (hubLocalization_aux_unit e)) u = 0
      rw [id,gainBalancingAtLargeCliqueModel_aux_public,LinearMap.comp_apply,hubLocalization_aux_unit,combination_single,LinearMap.fst_apply]
      exact F.F.even e
    have zero : m (hubLocalization_aux_unit e) = 0 := by
      ext i
      by_cases hi : i = e
      · subst i
        simp [m,Device.keep,h]
      simp [m,Device.keep,Set.indicator,hubLocalization_aux_unit,Pi.single_eq_of_ne hi]
    change ∑ u, gainBalancingAtLargeCliqueModel_aux_public F (m (hubLocalization_aux_unit e)) u = 0
    simp [zero]
  obtain ⟨Z,conn,dom,pub,_,same⟩ := hubLocalization_aux_realize _ _ f cells ⟨cells.1,parts⟩ even
  have gain (x) : combination γ x = combination η (m x) := DFunLike.congr_fun (hubLocalization_aux_columnMap g) x
  refine ⟨Z,γ,conn,hubLocalization_aux_masked F Z η γ V _ rep ?_ gain,dom,pub,gain,
    fun i j h ↦ ref i j ((same i j).mp h)⟩
  intro x
  have formula (H : Frame E Θ) (y) :
      combination H.F.column y = 0 ↔ y ∈ gainBalancingAtLargeCliqueModel_aux_domain H ⊓ LinearMap.ker (gainBalancingAtLargeCliqueModel_aux_public H) := by
    rw [← (hubLocalization_aux_frame H).1,gainBalancingAtLargeCliqueModel_aux_dual,LinearMap.mem_ker]
  rw [formula,formula,dom,pub,← FoldList.kernels (gainBalancingAtLargeCliqueModel_aux_domain F) (gainBalancingAtLargeCliqueModel_aux_public F) O]
  rfl

private theorem hubLocalization_aux_locate {Z : Frame E Θ} (dom : gainBalancingAtLargeCliqueModel_aux_domain Z = hubLocalization_aux_mixed F R O)
    (pub : gainBalancingAtLargeCliqueModel_aux_public Z = (gainBalancingAtLargeCliqueModel_aux_public F).comp (hubLocalization_aux_slice F R))
    {k : ℕ} (η : E → Cliques.Bits k) (con : F.Connected) (off : Disjoint R O)
    (i : E) (act : (hubLocalization_aux_T F i ∩ R).Nontrivial) :
    ∃ e, hubLocalization_aux_name F e = i ∧ hubLocalization_aux_T F i ∩ R ⊆ hubLocalization_aux_T Z (hubLocalization_aux_name Z e) := by
  let S := hubLocalization_aux_name F ⁻¹' {i}
  have live : (inners (hubLocalization_aux_T F) R i).Nonempty := by
    rw [inners,ite_eq_left act]
    exact act.nonempty
  have some := boundary_fiber (show (hubLocalization_aux_T F i).Nonempty from
    act.nonempty.mono Set.inter_subset_left)
  obtain ⟨comp,small,even⟩ := (hubLocalization_aux_display F η con).local_data i some
  have keep (x) (hx : x ∈ privateSpace (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) i)
      (sub : hubLocalization_aux_T F i ⊆ R) : x ∈ gainBalancingAtLargeCliqueModel_aux_domain Z := by
    rw [dom,Submodule.mem_comap,hubLocalization_aux_keep F R live x (Pair.mem_onSet.mp hx).2]
    refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
    funext v
    change gainBalancingAtLargeCliqueModel_aux_public F x v = 0
    exact by_contra fun nz ↦ Set.disjoint_left.mp off (sub ⟨_,⟨x,hx,rfl⟩,nz⟩) v.property
  by_cases sub : hubLocalization_aux_T F i ⊆ R
  · obtain ⟨e,he⟩ := some
    let D := hubLocalization_aux_name Z ⁻¹' {hubLocalization_aux_name Z e}
    have closed : ClosedOn (gainBalancingAtLargeCliqueModel_aux_domain F) (S ∩ D) := by
      intro x hx
      have cut : S.indicator x ∈ privateSpace (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) i :=
        Pair.mem_onSet.mpr ⟨comp.2.1 _ hx,Set.support_indicator_subset⟩
      have eq : (S ∩ D).indicator x = D.indicator (S.indicator x) := by
        funext j
        by_cases hj : j ∈ D <;> simp [Set.indicator,hj]
      rw [eq]
      have h := (hubLocalization_aux_frame Z).2.1 {hubLocalization_aux_name Z e} _ (keep _ cut sub)
      rw [dom,Submodule.mem_comap,hubLocalization_aux_keep F R live _ (by
        rw [← eq]; exact Set.support_indicator_subset.trans Set.inter_subset_left)] at h
      exact h.1
    have eq := comp.2.2 _ Set.inter_subset_left ⟨e,he,rfl⟩ closed
    have inside : S ⊆ D := eq.symm.subset.trans Set.inter_subset_right
    refine ⟨e,he,?_⟩
    rintro v ⟨⟨y,⟨x,hx,rfl⟩,nz⟩,_⟩
    have mem : x ∈ privateSpace (gainBalancingAtLargeCliqueModel_aux_domain Z) (hubLocalization_aux_name Z) (hubLocalization_aux_name Z e) :=
      Pair.mem_onSet.mpr ⟨keep _ hx sub,(Pair.mem_onSet.mp hx).2.trans inside⟩
    exact ⟨_,⟨x,mem,rfl⟩,by rw [pub,LinearMap.comp_apply,hubLocalization_aux_keep F R live x (Pair.mem_onSet.mp hx).2]; exact nz⟩
  obtain ⟨u,hu,v,hv,ne⟩ := act
  have lt := Set.ncard_lt_ncard (show hubLocalization_aux_T F i ∩ R ⊂ hubLocalization_aux_T F i from
    ⟨Set.inter_subset_left,fun back ↦ sub (fun _ hx ↦ (back hx).2)⟩)
  have pairSub : ({u,v} : Set Θ) ⊆ hubLocalization_aux_T F i ∩ R :=
    Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have eq := Set.eq_of_subset_of_ncard_le pairSub (by rw [Set.ncard_pair ne]; have := hubLocalization_aux_small F i; omega)
  obtain ⟨x,elem,fx⟩ := (contactPairs _ _ comp _ even small).2.2 u hu.1 v hv.1 ne
  have mem := ThroughSlots.keep (tag := hubLocalization_aux_name F) (i := i) elem.1 fx off hu.2 hv.2
  have old : Pair.Elementary (hubLocalization_aux_foldSpace F O) x := by
    have h := Pair.elementary_of_onSet elem
    exact ⟨mem.1,h.2.1,fun y hy ↦ h.2.2 y hy.1⟩
  have folded : Pair.Elementary (privateSpace (hubLocalization_aux_foldSpace F O) (hubLocalization_aux_name F) i) x :=
    ⟨mem,old.2.1,fun y hy ↦ old.2.2 y hy.1⟩
  rw [← hubLocalization_aux_single F R O live,← dom] at folded
  have new := Pair.elementary_of_onSet folded
  obtain ⟨j,supp⟩ := new.one_cell (hubLocalization_aux_frame Z).2.1
  obtain ⟨e,hit⟩ := Function.ne_iff.mp new.2.1
  have hj : x ∈ privateSpace (gainBalancingAtLargeCliqueModel_aux_domain Z) (hubLocalization_aux_name Z) j := Pair.mem_onSet.mpr ⟨new.1,supp⟩
  refine ⟨e,(Pair.mem_onSet.mp elem.1).2 hit,?_⟩
  rw [show hubLocalization_aux_name Z e = j from supp hit]
  intro a ha
  refine ⟨_,⟨x,hj,rfl⟩,?_⟩
  change a ∈ support (gainBalancingAtLargeCliqueModel_aux_public Z x)
  rw [pub,LinearMap.comp_apply,hubLocalization_aux_keep F R live x (Pair.mem_onSet.mp elem.1).2,fx,
    Relations.support_pair ne,eq]
  exact ha

end

section

open Shared.Clique Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F Z : Frame E Θ)
    {R O : Set Θ} {n k : ℕ}

private theorem hubLocalization_aux_centers (dom : gainBalancingAtLargeCliqueModel_aux_domain Z = hubLocalization_aux_mixed F R O)
    (pub : gainBalancingAtLargeCliqueModel_aux_public Z = (gainBalancingAtLargeCliqueModel_aux_public F).comp (hubLocalization_aux_slice F R))
    (ref : Refines (hubLocalization_aux_name Z) (hubLocalization_aux_name F))
    (η : E → Cliques.Bits k) (con : F.Connected) (off : Disjoint R O)
    {S : Set Θ} (sub : S ⊆ R) : Clique.Represents (inners (hubLocalization_aux_T F) S) (hubLocalization_aux_T Z) := by
  have each (i) : ∃ e, (inners (hubLocalization_aux_T F) S i).Nonempty →
      hubLocalization_aux_name F e = i ∧ inners (hubLocalization_aux_T F) S i ⊆ hubLocalization_aux_T Z (hubLocalization_aux_name Z e) := by
    by_cases live : (inners (hubLocalization_aux_T F) S i).Nonempty
    · have act := Interior.many live
      have inc : hubLocalization_aux_T F i ∩ S ⊆ hubLocalization_aux_T F i ∩ R := Set.inter_subset_inter_right _ sub
      obtain ⟨e,he,all⟩ := hubLocalization_aux_locate F R O dom pub η con off i (act.mono inc)
      exact ⟨e,fun _ ↦ ⟨he,by rw [inners,ite_eq_left act]; exact inc.trans all⟩⟩
    exact ⟨i,fun h ↦ (live h).elim⟩
  choose e spec using each
  refine ⟨hubLocalization_aux_name Z ∘ e,?_,fun i hi ↦ (spec i hi).2⟩
  intro i hi j hj same
  exact (spec i hi).1.symm.trans ((ref _ _ same).trans (spec j hj).1)

private theorem hubLocalization_aux_carryModel [Nonempty Θ] {P : Set E} {q : Clique.Edge n → E} {p : Θ → Θ}
    {r : Fin n → Θ} {Y : Set Θ} {B : Set (Θ ⊕ E)}
    (region : Region (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r Y B)
    (rep : Clique.Represents (inners (hubLocalization_aux_T F) (publicPart B)) (hubLocalization_aux_T Z)) :
    ∃ M : CliqueModel Z.adjacency n, ∀ i x, Sum.inl x ∈ M.branch i ↔
      x ∈ publicPart B ∧ p x = p (r i) := by
  obtain ⟨L,full,sub,align⟩ := region.model
  let K := fun i ↦ L i ∩ trimPart (hubLocalization_aux_T F) B
  have roots (i) : Sum.inl (r i) ∈ L i := (align _ _).mpr ⟨region.reps i,rfl⟩
  have inner := innerModel (hubLocalization_aux_T F) Y B L region.inside region.closed full sub
    (fun i ↦ ⟨_,roots i⟩)
  obtain ⟨J,model,ordinary⟩ := transferBranches _ _ K rep inner
    (fun i ↦ ⟨r i,roots i,region.reps i,trivial⟩)
  obtain ⟨M,eq⟩ := hubLocalization_aux_suppress Z J model
    (fun i ↦ ⟨r i,(ordinary _ _).mpr ⟨roots i,region.reps i,trivial⟩⟩)
  refine ⟨M,?_⟩
  intro i x
  rw [eq,ordinary]
  exact ⟨fun h ↦ (align i x).mp h.1,fun h ↦ ⟨(align i x).mpr h,h.1,trivial⟩⟩

private theorem hubLocalization_aux_uniform (M : CliqueModel Z.adjacency n) (Y : Set Θ)
    (γ : E → Cliques.Bits k) {G : BinarySpace (Fin k)} (φ : Θ → Cliques.Bits k)
    (uniform : ∀ S, Z.Traverses (geelenGerards_aux_core M (Sum.inl '' Y)) S →
      (∑ e ∈ S, (γ e + ∑ v, (Z.F.column e).1 v • φ v)) ∈ G)
    {u v} (hu : Sum.inl u ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (hv : Sum.inl v ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (ne : u ≠ v) (x) (elem : Pair.Elementary (gainBalancingAtLargeCliqueModel_aux_domain Z) x)
    (eq : gainBalancingAtLargeCliqueModel_aux_public Z x = Relations.pair u v) :
    combination γ x + combination φ (Relations.pair u v) ∈ G := by
  have read := uniform _ (hubLocalization_aux_traverse Z M Y elem hu hv ne eq)
  rw [← eq,largeCliquesForceGraphicFrame_aux_value γ,gainBalancingAtLargeCliqueModel_aux_public,LinearMap.comp_apply,LinearMap.fst_apply,largeCliquesForceGraphicFrame_aux_value Z.F.column,
    Prod.fst_sum,map_sum]
  simpa only [Finset.sum_add_distrib,combination,LinearMap.sum_apply,
    LinearMap.smulRight_apply,LinearMap.proj_apply] using read

private theorem hubLocalization_aux_through (dom : gainBalancingAtLargeCliqueModel_aux_domain Z = hubLocalization_aux_mixed F R O)
    (pub : gainBalancingAtLargeCliqueModel_aux_public Z = (gainBalancingAtLargeCliqueModel_aux_public F).comp (hubLocalization_aux_slice F R))
    (η γ : E → Cliques.Bits k) (con : F.Connected)
    (gain : ∀ x, combination γ x = combination η (hubLocalization_aux_slice F R x))
    (clear : Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η) R)
    (off : Disjoint R O) (M : CliqueModel Z.adjacency n) (Y : Set Θ)
    {G : BinarySpace (Fin k)} (φ : Θ → Cliques.Bits k)
    (uniform : ∀ S, Z.Traverses (geelenGerards_aux_core M (Sum.inl '' Y)) S →
      (∑ e ∈ S, (γ e + ∑ v, (Z.F.column e).1 v • φ v)) ∈ G)
    (i : E) (u) (hu : u ∈ R) (v) (hv : v ∈ R) (ne : u ≠ v)
    (left : Sum.inl u ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (right : Sum.inl v ∈ geelenGerards_aux_core M (Sum.inl '' Y))
    (x) (elem : Pair.Elementary (privateSpace (hubLocalization_aux_foldSpace F O) (hubLocalization_aux_name F) i) x)
    (eq : gainBalancingAtLargeCliqueModel_aux_public F x = Relations.pair u v) : combination η x ∈ G := by
  obtain ⟨tu,tv⟩ := ThroughSlots.ends elem.1 eq ne
  have act : (hubLocalization_aux_T F i ∩ R).Nontrivial := ⟨u,⟨tu,hu⟩,v,⟨tv,hv⟩,ne⟩
  have live : (inners (hubLocalization_aux_T F) R i).Nonempty := by rw [inners,ite_eq_left act]; exact act.nonempty
  have all (y) (el : Pair.Elementary (privateSpace (hubLocalization_aux_foldSpace F O) (hubLocalization_aux_name F) i) y)
      (e : gainBalancingAtLargeCliqueModel_aux_public F y = Relations.pair u v) :
      combination η y + combination φ (Relations.pair u v) ∈ G := by
    have fix := hubLocalization_aux_keep F R live y (Pair.mem_onSet.mp el.1).2
    rw [← hubLocalization_aux_single F R O live,← dom] at el
    have val := hubLocalization_aux_uniform Z M Y γ φ uniform left right ne y (Pair.elementary_of_onSet el)
      (by rw [pub,LinearMap.comp_apply,fix,e])
    rwa [gain,fix] at val
  obtain ⟨comp,small,even⟩ := (hubLocalization_aux_display F η con).local_data i (boundary_fiber ⟨u,tu⟩)
  obtain ⟨y,el,e⟩ := (contactPairs _ _ comp _ even small).2.2 u tu v tv ne
  have zero := clear.through i u hu v hv ne y el e
  have kept := ThroughSlots.keep (tag := hubLocalization_aux_name F) (i := i) el.1 e off hu hv
  have new : Pair.Elementary (privateSpace (hubLocalization_aux_foldSpace F O) (hubLocalization_aux_name F) i) y :=
    ⟨kept,el.2.1,fun w h ↦ el.2.2 w (ThroughSlots.old h)⟩
  have h := G.sub_mem (all x elem eq) (all y new e)
  simpa only [zero,zero_add,add_sub_cancel_right] using h

end

section

open Shared.Clique Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ)
    {k n d s K c : ℕ} {P Q : Set E} {Y : Set Θ}
    {q : Clique.Edge n → E} {p : Θ → Θ} {r : Fin n → Θ}

-- Use the disjoint-pair bound of Proposition 7.8 on the active cells.
-- In each surviving mixed link the original zero traversal cancels the
-- endpoint potentials of every through traversal on the same pair.
private theorem hubLocalization_aux_cutDown (bound : gainBalancingAtLargeCliqueModel_aux_bound K d c)
    (V : BinarySpace E) (η : E → Cliques.Bits k) (con : F.Connected)
    (rep : F.Gained V η d) (hk : k ≤ d) (low : layers V ≤ K)
    (classes : ClassModel (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r)
    (marks : Set.range q ⊆ Q)
    (N : CliqueModel (hubLocalization_aux_bipartite (hubLocalization_aux_T F)) n)
    (align : ∀ i x, Sum.inl x ∈ N.branch i ↔ p x = p (r i))
    (hY : Y.ncard ≤ d) (big : 5 ≤ s) (enough : s + d + c ≤ n)
    (reg : Region (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r Y
      (geelenGerards_aux_core N (Sum.inl '' Y)))
    (clear : Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η)
      (publicPart (geelenGerards_aux_core N (Sum.inl '' Y)))) :
    hubLocalization_aux_prepared V Θ Q (Cliques.f K) (d+c+d) s := by
  let B := geelenGerards_aux_core N (Sum.inl '' Y)
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let _ : Nonempty Θ := ⟨r ⟨0,by omega⟩⟩
  have sep : SeparateEnds (hubLocalization_aux_T F) R O := outsideUnique _ _ _ reg.inside reg.closed
  have off : Disjoint R O := Set.disjoint_left.mpr fun _ h out ↦ out (.inl h)
  obtain ⟨Z,γ,conn,gained,dom,pub,gain,ref⟩ := hubLocalization_aux_build F R O η V rep sep
  have transfer (S : Set Θ) (h : S ⊆ R) := hubLocalization_aux_centers F Z dom pub ref η con off h
  obtain ⟨M,cross⟩ := hubLocalization_aux_carryModel F Z reg (transfer R (Set.Subset.refl R))
  obtain ⟨X,size,G,φ,cost,uniform⟩ := bound Z _ γ M conn gained
    ((largeCliquesForceGraphicFrame_aux_mask _ _).trans low) hk (by omega)
  let Y' := Y ∪ X
  have few : Y'.ncard ≤ d + c := (Set.ncard_union_le _ _).trans (Nat.add_le_add hY size)
  let B' := geelenGerards_aux_core N (Sum.inl '' Y')
  let R' := publicPart B'
  have sub : R' ⊆ R := fun _ h ↦
    geelenGerards_aux_nested N (Set.image_mono Set.subset_union_left) h
  obtain ⟨strong,a,v,region,mem⟩ := hubLocalization_aux_region F classes N align Y' big (by omega)
  have avoid : Disjoint R' X := Set.disjoint_left.mpr fun x hx ox ↦
    region.inside hx ⟨x,.inr ox,rfl⟩
  have inside : Sum.inl '' R' ⊆ geelenGerards_aux_core M (Sum.inl '' X) := by
    refine hubLocalization_aux_inside Z M (hubLocalization_aux_carry strong (transfer R' sub)) avoid a (by omega) ?_
    intro i
    have same := (align _ _).mp (mem i)
    refine ⟨Set.disjoint_left.mpr ?_,v i,region.reps i,
      (cross _ _).mpr ⟨sub (region.reps i),same⟩⟩
    rintro _ h ⟨x,hx,rfl⟩
    exact region.away i x (((cross _ _).mp h).2.trans same.symm) (.inr hx)
  refine hubLocalization_aux_reduce F V η con rep (by omega) (by omega) region strong sub
    (show Y ⊆ Y' from Set.subset_union_left) clear G cost ?_
    (fun _ ⟨e,eq⟩ ↦ marks ⟨onEdges a e,eq⟩) (by omega)
  intro i u hu v hv ne
  exact hubLocalization_aux_through F Z dom pub η γ con gain clear off M X φ uniform i u (sub hu)
    v (sub hv) ne (inside ⟨u,hu,rfl⟩) (inside ⟨v,hv,rfl⟩)

end

theorem hubLocalization_aux_prepare (K d : ℕ) :
    ∃ D, ∀ s : ℕ, 5 ≤ s → ∃ N : ℕ, ∀ {E Θ : Type} [Fintype E] [Fintype Θ]
      (V : BinarySpace E) (F : Frame E Θ) (P Q : Set E) (m : ℕ),
      layers V ≤ K → N ≤ m → F.ZeroGains V P Q d m → hubLocalization_aux_prepared V Θ Q (f K) D s := by
  obtain ⟨b,pos,rank⟩ := gainBalancingAtLargeCliqueModel_aux_boundRank K d
  obtain ⟨c,bound⟩ := gainBalancingAtLargeCliqueModel_aux_fromDimension pos rank
  refine ⟨d+c+d,?_⟩
  intro s big
  let n := s+d+c+2*(d+1)
  obtain ⟨N,select⟩ := hubLocalization_aux_classes (n+d)
  refine ⟨N+d+3,?_⟩
  rintro E Θ _ _ V F P Q m low large
    ⟨con,k,η,J,hk,rep,⟨Y,M,hY,block,sub,pins⟩,zero⟩
  obtain ⟨q,p,r,a,marks,cls,meet,away⟩ := select F M (by omega) pins
  obtain ⟨L,align,clear⟩ := hubLocalization_aux_initial F M block sub η con zero cls a meet away
    (by unfold n; omega) (by omega)
  obtain ⟨_,j,v,reg,hit⟩ := hubLocalization_aux_region F cls L align Y (s := n)
    (by unfold n; omega) (by omega)
  let H := hubLocalization_aux_induce L j
  have eq : geelenGerards_aux_core L (Sum.inl '' Y) = geelenGerards_aux_core H (Sum.inl '' Y) := by
    apply gainBalancingAtLargeCliqueModel_aux_compare L H j.toEmbedding
    · exact fun i ↦ ⟨_,hit i,hit i⟩
    have h : (Sum.inl '' Y : Set (Θ ⊕ E)).ncard ≤ d := (Set.ncard_image_le (Set.toFinite _)).trans hY
    unfold n
    omega
  have ord (i x) : Sum.inl x ∈ H.branch i ↔ p x = p (v i) := by
    rw [(align _ _).mp (hit i)]
    exact align _ _
  have labels : Set.range (q ∘ Clique.onEdges j) ⊆ Q :=
    fun _ ⟨e,h⟩ ↦ marks ⟨_,h⟩
  have model := reg.classes
  rw [eq] at reg clear
  exact hubLocalization_aux_cutDown F bound V η con rep hk low model labels H ord hY big (by unfold n; omega) reg clear

def hubLocalization_aux_testing (k d : ℕ) : Prop :=
  ∃ D n : ℕ, d ≤ D ∧ ∀ {E : Type} [Fintype E] {m : ℕ}
    (W : BinarySpace E) (H : Hub E) (M : CliqueModel H.adjacency m),
    n ≤ m → hubLocalization_aux_standard H W d → hubLocalization_aux_test H M W k D

theorem hubLocalization_aux_larger {E : Type} (H : Hub E) {W : BinarySpace E} {d D : ℕ}
    (h : H.Presentation W d) (le : d ≤ D) : H.Presentation W D :=
  ⟨h.1.trans le,h.2.1.trans le,h.2.2⟩

section

open Shared.Terminal

variable {E W : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]

-- In a component of the outside equations, simultaneous nonvanishing
-- detects an elementary expression of y with a nonzero remainder.
private theorem hubLocalization_aux_outside (X : BinarySpace E) (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    (a : W →ₗ[𝔽₂] 𝔽₂) (y : W)
    (no : ∀ z, Pair.Elementary X z → a (m z) ≠ 0 → m z = y) :
    ∃ D : Set E, ∀ x ∈ X, m (D.indicator x) = a (m x) • y := by
  obtain ⟨p,ind,part⟩ := Clique.splitComponents X
  let r := a.comp m
  let b := m - r.smulRight y
  let A := {i | ∃ x ∈ Pair.onSet X (p ⁻¹' {i}), r x ≠ 0}
  have killed (i) (hi : i ∈ A) (z) (hz : z ∈ Pair.onSet X (p ⁻¹' {i})) :
      m z = r z • y := by
    obtain ⟨w,hw,nz⟩ := hi
    obtain ⟨e,he⟩ := Function.ne_iff.mp (show w ≠ 0 from fun h ↦ nz (by rw [h,map_zero]))
    have eq : p e = i := (Pair.mem_onSet.mp hw).2 he
    have comp : Clique.Component X (p ⁻¹' {i}) := eq ▸ part e
    by_contra ne
    have live : b z ≠ 0 := sub_ne_zero.mpr ne
    obtain ⟨g,hit,_⟩ := Submodule.exists_le_ker_of_notMem
      (show b z ∉ (⊥ : Submodule 𝔽₂ W) from live)
    obtain ⟨v,el,u,h⟩ := Clique.together X _ comp r (g.comp b) ⟨w,hw,nz⟩ ⟨z,hz,hit⟩
    have value := no v (Pair.elementary_of_onSet el) u
    have zero : b v = 0 := by
      change m v - r v • y = 0
      rw [value,Relations.nz_one u,one_smul,sub_self]
    exact h (by rw [LinearMap.comp_apply,zero,map_zero])
  refine ⟨p ⁻¹' A,?_⟩
  intro x hx
  have formula (i) :
      m ((p ⁻¹' A).indicator (hubLocalization_aux_block p i x)) = r (hubLocalization_aux_block p i x) • y := by
    have mem : hubLocalization_aux_block p i x ∈ Pair.onSet X (p ⁻¹' {i}) :=
      Pair.mem_onSet.mpr ⟨ind {i} x hx,Set.support_indicator_subset⟩
    by_cases h : i ∈ A
    · have same : (p ⁻¹' A).indicator (hubLocalization_aux_block p i x) = hubLocalization_aux_block p i x :=
        Set.indicator_eq_self.mpr fun j he ↦ show p j ∈ A from
          (show p j = i from (Pair.mem_onSet.mp mem).2 he).symm ▸ h
      rw [same,killed i h _ mem]
    have zero : (p ⁻¹' A).indicator (hubLocalization_aux_block p i x) = 0 := by
      ext e
      by_cases he : p e = i
      · simp [Set.indicator,he,h]
      simp [Set.indicator,hubLocalization_aux_blockEntry,he]
    have off : r (hubLocalization_aux_block p i x) = 0 := by_contra fun nz ↦ h ⟨_,mem,nz⟩
    rw [zero,map_zero,off,zero_smul]
  change m (Device.keep (p ⁻¹' A) x) = r x • y
  rw [← hubLocalization_aux_assemble p x,map_sum,map_sum,map_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ formula i

private theorem hubLocalization_aux_pivot (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    {S P : Set E} (comp : Clique.Component (LinearMap.ker m) S) (sub : P ⊆ S)
    (hit : P.Nonempty) (y : W) (live : y ≠ 0) (mem : y ∈ (only S).map m) :
    ∃ z : E → 𝔽₂, support z ⊆ S \ P ∧ y - m z ∈ (only P).map m ∧ y - m z ≠ 0 ∧
      ∀ x : E → 𝔽₂, support x ⊆ support z → m x ∈ (only P).map m → x = 0 := by
  let L := (only P).map m
  by_cases old : y ∈ L
  · exact ⟨0,by simp,by rw [map_zero,sub_zero]; exact old,by simpa using live,fun x h _ ↦
      Relations.bits_equal (Set.Subset.antisymm h (by simp))⟩
  obtain ⟨a,nz,ker⟩ := Submodule.exists_le_ker_of_notMem old
  have one := Relations.nz_one nz
  let U := S \ P
  let b := (LinearMap.id : W →ₗ[𝔽₂] W) - a.smulRight y
  let X := only U ⊓ L.comap (b.comp m)
  have slice (x : E → 𝔽₂) (hx : support x ⊆ S) :
      m x - m (U.indicator x) ∈ L := by
    refine ⟨x - U.indicator x,mem_only.mpr ?_,map_sub ..⟩
    intro i hi
    have out : i ∉ U := fun h ↦ hi (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    exact by_contra fun h ↦ out ⟨hx (fun e ↦ hi
      (sub_eq_zero.mpr (e.trans (Set.indicator_of_notMem out x).symm))),h⟩
  have cut (x : E → 𝔽₂) (hx : support x ⊆ S) (ok : b (m x) = 0) :
      U.indicator x ∈ X ∧ a (m (U.indicator x)) = a (m x) := by
    have h := slice x hx
    have eq : a (m x) = a (m (U.indicator x)) := by
      have t := LinearMap.mem_ker.mp (ker h)
      rwa [map_sub,sub_eq_zero] at t
    refine ⟨⟨mem_only.mpr Set.support_indicator_subset,?_⟩,eq.symm⟩
    change m (U.indicator x) - a (m (U.indicator x)) • y ∈ L
    change m x - a (m x) • y = 0 at ok
    rw [← eq,← sub_eq_zero.mp ok]
    exact by simpa only [neg_sub] using L.neg_mem h
  have good : ∃ z, Pair.Elementary X z ∧ a (m z) ≠ 0 ∧ m z ≠ y := by
    by_contra! fail
    obtain ⟨D,proj⟩ := hubLocalization_aux_outside X m a y fail
    have closed : Clique.ClosedOn (LinearMap.ker m) (D ∩ U) := by
      intro x hx
      let w := S.indicator x
      have supp : support w ⊆ S := Set.support_indicator_subset
      have zero := LinearMap.mem_ker.mp (comp.2.1 x hx)
      change m w = 0 at zero
      obtain ⟨mem,eq⟩ := cut w supp (by rw [zero,map_zero])
      have same : (D ∩ U).indicator x = D.indicator (U.indicator w) := by
        ext i
        by_cases l : i ∈ S <;> by_cases r : i ∈ P <;> simp [U,w,Set.indicator,l,r]
      rw [LinearMap.mem_ker,same,proj _ mem,eq,zero,map_zero,zero_smul]
    obtain ⟨x,hx,rfl⟩ := mem
    obtain ⟨mx,eq⟩ := cut x (mem_only.mp hx) (by
      change m x - a (m x) • m x = 0
      rw [one,one_smul,sub_self])
    have val := proj _ mx
    rw [eq,one,one_smul] at val
    have ne : D.indicator (U.indicator x) ≠ 0 := fun h ↦ live (by rw [← val,h,map_zero])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have hD : i ∈ D := Set.support_indicator_subset hi
    have hU : i ∈ U := Set.support_indicator_subset (show i ∈ support (U.indicator x) by
      rw [Set.indicator_of_mem hD] at hi; exact hi)
    have all := comp.2.2 _ (Set.inter_subset_right.trans (show U ⊆ S from Set.sdiff_subset))
      ⟨i,hD,hU⟩ closed
    obtain ⟨j,hj⟩ := hit
    exact (all.ge (sub hj)).2.2 hj
  obtain ⟨z,hz,az,diff⟩ := good
  have value : m z - a (m z) • y ∈ L := hz.1.2
  rw [Relations.nz_one az,one_smul] at value
  refine ⟨z,mem_only.mp hz.1.1,?_,sub_ne_zero.mpr diff.symm,?_⟩
  · exact by simpa only [neg_sub] using L.neg_mem value
  intro x sx h
  have zero := LinearMap.mem_ker.mp (ker h)
  have mx : x ∈ X := by
    refine ⟨mem_only.mpr (sx.trans (mem_only.mp hz.1.1)),?_⟩
    change m x - a (m x) • y ∈ L
    rwa [zero,zero_smul,sub_zero]
  exact by_contra fun ne ↦ az ((congrArg (fun v ↦ a (m v))
    (Relations.bits_equal (Set.Subset.antisymm (hz.2.2 x mx ne sx) sx))).trans zero)

end

section

open Shared.Terminal

variable {E W : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]

omit [Fintype E] in
private theorem hubLocalization_aux_spanMono (m : (E → 𝔽₂) →ₗ[𝔽₂] W) {A B : Set E} (le : A ⊆ B) :
    (only A).map m ≤ (only B).map m :=
  Submodule.map_mono fun _ h ↦ mem_only.mpr ((mem_only.mp h).trans le)

private theorem hubLocalization_aux_extend (m : (E → 𝔽₂) →ₗ[𝔽₂] W) {S P Q : Set E}
    (sub : P ⊆ S) (small : Q ⊆ S \ P)
    (ind : ∀ x : E → 𝔽₂, support x ⊆ Q → m x ∈ (only P).map m → x = 0) :
    ∃ J, P ∪ Q ⊆ J ∧ J ⊆ S ∧ (only S).map m ≤ (only J).map m ∧
      ∀ x ∈ LinearMap.ker m, support x ⊆ J → support x ⊆ P := by
  let L := (only P).map m
  let family := {D : Set E | Q ⊆ D ∧ D ⊆ S \ P ∧
    ∀ x : E → 𝔽₂, support x ⊆ D → m x ∈ L → x = 0}
  obtain ⟨D,⟨inc,ds,free⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨Q,Set.Subset.refl _,small,ind⟩
  let J := P ∪ D
  let T := (only J).map m
  have lo : L ≤ T := hubLocalization_aux_spanMono m Set.subset_union_left
  refine ⟨J,Set.union_subset_union_right _ inc,Set.union_subset sub
    (ds.trans Set.sdiff_subset),?_,?_⟩
  · rw [← lin_columns m S]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ J
    · exact ⟨hubLocalization_aux_unit i,mem_only.mpr (by simpa [hubLocalization_aux_unit] using h),rfl⟩
    have out : i ∉ D := fun a ↦ h (.inr a)
    have bad : insert i D ∉ family := fun a ↦ by
      have le := best _ a
      rw [Set.ncard_insert_of_notMem out] at le
      omega
    have fail : ¬ ∀ x : E → 𝔽₂, support x ⊆ insert i D → m x ∈ L → x = 0 :=
      fun a ↦ bad ⟨inc.trans (Set.subset_insert ..),
        Set.insert_subset ⟨hi,fun b ↦ h (.inl b)⟩ ds,a⟩
    push Not at fail
    obtain ⟨x,sx,hx,nx⟩ := fail
    have xi : x i ≠ 0 := fun e ↦ nx (free x
      (fun j hj ↦ (sx hj).resolve_left (fun eq ↦ hj (eq.symm ▸ e))) hx)
    have rest : m (x - hubLocalization_aux_unit i) ∈ T := by
      refine ⟨_,mem_only.mpr ?_,rfl⟩
      intro j hj
      by_cases eq : j = i
      · subst j
        exact (hj (by simp [hubLocalization_aux_unit,Relations.nz_one xi])).elim
      have nz : x j ≠ 0 := fun e ↦ hj (by simp [e,hubLocalization_aux_unit,Pi.single_eq_of_ne eq])
      exact .inr ((sx nz).resolve_left eq)
    have val := T.sub_mem (lo hx) rest
    rw [map_sub,sub_sub_cancel] at val
    exact val
  intro x hx supp
  let y := D.indicator x
  have py : support (x-y) ⊆ P := by
    intro e he
    have away : e ∉ D := fun h ↦ he (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    exact (supp (show x e ≠ 0 from fun h ↦ he
      (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem away x).symm)))).resolve_right away
  have value : m (x-y) ∈ L := ⟨_,mem_only.mpr py,rfl⟩
  rw [map_sub,LinearMap.mem_ker.mp hx,zero_sub,Submodule.neg_mem_iff] at value
  rwa [free y Set.support_indicator_subset value,sub_zero] at py

private theorem hubLocalization_aux_adapt (m : (E → 𝔽₂) →ₗ[𝔽₂] W) {S P : Set E}
    (comp : Clique.Component (LinearMap.ker m) S) (sub : P ⊆ S)
    (y : W) (mem : y ∈ (only S).map m) :
    ∃ J, P ⊆ J ∧ J ⊆ S ∧ (only S).map m ≤ (only J).map m ∧
      (∀ x ∈ LinearMap.ker m, support x ⊆ J → support x ⊆ P) ∧
      (P.Nonempty → y ≠ 0 → ∃ x : E → 𝔽₂, support x ⊆ J ∧ m x = y ∧ m (P.indicator x) ≠ 0) := by
  by_cases active : P.Nonempty ∧ y ≠ 0
  · obtain ⟨z,out,inside,nz,ind⟩ := hubLocalization_aux_pivot m comp sub active.1 y active.2 mem
    obtain ⟨J,inc,le,sp,free⟩ := hubLocalization_aux_extend m sub out ind
    obtain ⟨x,hx,eq⟩ := inside
    have sx := mem_only.mp hx
    refine ⟨J,Set.subset_union_left.trans inc,le,sp,free,fun _ _ ↦ ⟨x+z,?_,?_,?_⟩⟩
    · exact (support_add _ _).trans ((Set.union_subset_union_left _ sx).trans inc)
    · rw [map_add,eq,sub_add_cancel]
    have same : P.indicator (x+z) = x := by
      ext i
      by_cases h : i ∈ P
      · have zero : z i = 0 := by_contra fun he ↦ (out he).2 h
        simp [h,zero]
      have zero : x i = 0 := by_contra fun he ↦ h (sx he)
      simp [h,zero]
    rwa [same,eq]
  obtain ⟨J,inc,le,sp,free⟩ := hubLocalization_aux_extend m sub (Set.empty_subset _) (fun x h _ ↦
    funext fun i ↦ by_contra fun nz ↦ h nz)
  exact ⟨J,Set.subset_union_left.trans inc,le,sp,free,fun h n ↦ (active ⟨h,n⟩).elim⟩

end

section

open Shared.Terminal

variable {E W D : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]
    [AddCommGroup D] [Module 𝔽₂ D] (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] D) (S : Set E) (A : Submodule 𝔽₂ D) (l : D →ₗ[𝔽₂] 𝔽₂)
    (edges : Set D)

-- The correction records the change of public coordinates when contracting
-- a private basis. The sole private coordinate left on a star is its center.
private def hubLocalization_aux_contract (C : W →ₗ[𝔽₂] D) : Prop :=
  (∀ y ∈ (only S).map m, C y ∈ A) ∧
  (∀ y ∈ (only S).map m, l (C y) = 0 →
    ∃ x : E → 𝔽₂, support x ⊆ S ∧ m x = y ∧ q x = C y ∧
      ∀ e ∈ support x, q (hubLocalization_aux_unit e) = C (m (hubLocalization_aux_unit e))) ∧
  ∀ d ∈ edges, ∃ e ∈ S, q (hubLocalization_aux_unit e) - C (m (hubLocalization_aux_unit e)) = d

private theorem hubLocalization_aux_contractOfSlots (hq : ∀ x : E → 𝔽₂, support x ⊆ S → q x ∈ A)
    (hl : ∀ x, l (q x) = 0)
    {J : Set E} (inc : J ⊆ S) (span : (only S).map m ≤ (only J).map m)
    (r : (E → 𝔽₂) →ₗ[𝔽₂] D) (loc : ∀ x, r x ∈ A)
    (read : ∀ x ∈ LinearMap.ker m, support x ⊆ J → q x = r x)
    (pin : ∀ x : E → 𝔽₂, support x ⊆ J → l (r x) = 0 → ∃ z ∈ LinearMap.ker m,
      support z ⊆ J ∧ ∀ i, r (hubLocalization_aux_unit i) ≠ 0 → z i = x i)
    (slots : ∀ d ∈ edges, ∃ e ∈ J, r (hubLocalization_aux_unit e) = d) :
    ∃ C, hubLocalization_aux_contract m q S A l edges C ∧
      ∀ x : E → 𝔽₂, support x ⊆ J → C (m x) = q x - r x := by
  obtain ⟨C,hC⟩ := gainBalancingAtLargeCliqueModel_aux_factor (only J) m (q-r)
    (fun x hx zero ↦ sub_eq_zero.mpr (read x (LinearMap.mem_ker.mpr zero) (mem_only.mp hx)))
  have val (x : E → 𝔽₂) (h : support x ⊆ J) : C (m x) = q x - r x := hC x (mem_only.mpr h)
  have atSlot (i) (hi : i ∈ J) := val (hubLocalization_aux_unit i) (by simpa [hubLocalization_aux_unit] using hi)
  refine ⟨C,⟨?_,?_,?_⟩,val⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := span hy
    rw [val x (mem_only.mp hx)]
    exact A.sub_mem (hq _ ((mem_only.mp hx).trans inc)) (loc x)
  · intro y hy zero
    obtain ⟨x,hx,rfl⟩ := span hy
    have sub := mem_only.mp hx
    rw [val x sub,map_sub,hl,zero_sub,neg_eq_zero] at zero
    obtain ⟨z,hz,sz,agree⟩ := pin x sub zero
    have small : support (x-z) ⊆ J := by
      intro i hi
      by_contra out
      exact hi (sub_eq_zero.mpr ((show x i = 0 from by_contra fun e ↦ out (sub e)).trans
        (show z i = 0 from by_contra fun e ↦ out (sz e)).symm))
    have vanish (i) (hi : i ∈ support (x-z)) : r (hubLocalization_aux_unit i) = 0 :=
      by_contra fun h ↦ hi (sub_eq_zero.mpr (agree i h).symm)
    have ker : r (x-z) = 0 := by
      rw [← hubLocalization_aux_columnMap r,largeCliquesForceGraphicFrame_aux_value]
      exact Finset.sum_eq_zero fun i h ↦ vanish i (Finset.mem_filter.mp h).2
    have mx : m (x-z) = m x := by rw [map_sub,LinearMap.mem_ker.mp hz,sub_zero]
    refine ⟨_,small.trans inc,mx,?_,?_⟩
    · have h := val _ small
      rwa [mx,ker,sub_zero,eq_comm] at h
    intro i hi
    rw [atSlot i (small hi),vanish i hi,sub_zero]
  intro d hd
  obtain ⟨e,he,rfl⟩ := slots d hd
  exact ⟨e,inc he,by rw [atSlot e he,sub_sub_cancel]⟩

end

section

open Shared.Terminal

variable {E W D : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]
    [AddCommGroup D] [Module 𝔽₂ D] (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] D) (S : Set E) (A : Submodule 𝔽₂ D)

private theorem hubLocalization_aux_simpleContract (hq : ∀ x : E → 𝔽₂, support x ⊆ S → q x ∈ A)
    : ∃ C, hubLocalization_aux_contract m q S A 0 ∅ C := by
  obtain ⟨J,_,sub,span,free⟩ := hubLocalization_aux_extend m (Set.empty_subset S) (Set.empty_subset _)
    (fun _ h _ ↦ funext fun i ↦ by_contra fun e ↦ h e)
  obtain ⟨C,ok,_⟩ := hubLocalization_aux_contractOfSlots m q S A 0 ∅ hq (fun _ ↦ rfl)
    sub span 0 (fun _ ↦ A.zero_mem)
    (fun x hx h ↦ by rw [show x = 0 from funext fun i ↦
      by_contra fun e ↦ free _ hx h e,map_zero]; rfl)
    (fun _ _ _ ↦ ⟨0,Submodule.zero_mem _,by simp,fun _ e ↦ (e rfl).elim⟩) (by simp)
  exact ⟨C,ok⟩

private theorem hubLocalization_aux_vectorContract (hq : ∀ x : E → 𝔽₂, support x ⊆ S → q x ∈ A)
    (comp : Clique.Component (LinearMap.ker m) S) (w : E → 𝔽₂)
    (el : Pair.Elementary (Pair.onSet (LinearMap.ker m) S) w)
    (y : W) (mem : y ∈ (only S).map m) (a : D →ₗ[𝔽₂] 𝔽₂) (hit : a (q w) = 1) (t : 𝔽₂) :
    ∃ C, hubLocalization_aux_contract m q S A 0 {q w} C ∧ (y ≠ 0 → a (C y) = t) := by
  obtain ⟨hw,sub⟩ := Pair.mem_onSet.mp el.1
  obtain ⟨J,keep,inc,span,free,pivot⟩ := hubLocalization_aux_adapt m comp sub y mem
  obtain ⟨e,he⟩ := Function.ne_iff.mp el.2.1
  have pick : ∃ i ∈ support w, y ≠ 0 → ∃ x : E → 𝔽₂, support x ⊆ J ∧
      m x = y ∧ a (q x) - x i = t := by
    by_cases zero : y = 0
    · exact ⟨e,he,fun h ↦ (h zero).elim⟩
    obtain ⟨x,sx,mx,nz⟩ := pivot ⟨e,he⟩ zero
    by_contra! no
    have eq : (support w).indicator x = x e • w := by
      ext i
      by_cases h : w i = 0
      · simp [Set.indicator,h]
      have same : x i = x e :=
        (by decide : ∀ a b c d : 𝔽₂, a - b ≠ d → a - c ≠ d → b = c)
          _ _ _ _ ((no i h).2 x sx mx) ((no e he).2 x sx mx)
      rw [Set.indicator_of_mem (show i ∈ support w from h),Pi.smul_apply,
        Relations.nz_one h,smul_eq_mul,mul_one,same]
    exact nz (by rw [eq,map_smul,LinearMap.mem_ker.mp hw,smul_zero])
  obtain ⟨i,hi,choice⟩ := pick
  let r : (E → 𝔽₂) →ₗ[𝔽₂] D := (LinearMap.proj i).smulRight (q w)
  have wi : w i = 1 := Relations.nz_one hi
  have read (x) (hx : x ∈ LinearMap.ker m) (s : support x ⊆ J) : q x = r x := by
    by_cases zero : x = 0
    · rw [zero,map_zero,map_zero]
    have sx := free _ hx s
    have eq := Relations.bits_equal (Set.Subset.antisymm sx (el.2.2 x
      (Pair.mem_onSet.mpr ⟨hx,sx.trans sub⟩) zero sx))
    change q x = x i • q w
    rw [eq,wi,one_smul]
  have pin (x : E → 𝔽₂) : ∃ z ∈ LinearMap.ker m, support z ⊆ J ∧
      ∀ j, r (hubLocalization_aux_unit j) ≠ 0 → z j = x j := by
    refine ⟨x i • w,Submodule.smul_mem _ _ hw,?_,?_⟩
    · exact fun j hj ↦ keep (show w j ≠ 0 from fun eq ↦ hj (by simp [eq]))
    intro j h
    have ij : i = j := by_contra fun ne ↦ h (by simp [r,hubLocalization_aux_unit,Pi.single_eq_of_ne ne])
    subst j
    simp [wi]
  obtain ⟨C,ok,val⟩ := hubLocalization_aux_contractOfSlots m q S A 0 {q w} hq (fun _ ↦ rfl)
    inc span r (fun x ↦ A.smul_mem (x i) (hq _ sub)) read (fun x _ _ ↦ pin x)
    (by rintro _ rfl; exact ⟨i,keep hi,by simp [r,hubLocalization_aux_unit]⟩)
  refine ⟨C,ok,?_⟩
  intro hy
  obtain ⟨x,hx,rfl,h⟩ := choice hy
  rw [val x hx,map_sub]
  change a (q x) - a (x i • q w) = t
  rwa [map_smul,hit,smul_eq_mul,mul_one]

open GraphicFrames in
omit [Fintype E] in
private theorem hubLocalization_aux_odd {u v : E → 𝔽₂} {i j k : E}
    (types : ThreeTypes u v i j k) (hu : m u = 0) (hv : m v = 0)
    (w : E → 𝔽₂) (nz : m ((support u ∪ support v).indicator w) ≠ 0) :
    ∃ a b c, ThreeTypes u v a b c ∧ w a + w b + w c = 1 := by
  by_contra! no
  have val (a b c) (h : ThreeTypes u v a b c) : w a + w b + w c = 0 :=
    by_contra fun ne ↦ no a b c h (Relations.nz_one ne)
  obtain ⟨hi,hj,hk⟩ := types
  have base := val _ _ _ ⟨hi,hj,hk⟩
  have eq : (support u ∪ support v).indicator w = w i • u + w j • v := by
    ext e
    by_cases z : u e = 0
    · by_cases z' : v e = 0
      · simp [Set.indicator,z,z']
      have h := val i e k ⟨hi,Prod.ext z (Relations.nz_one z'),hk⟩
      have same : w e = w j := add_left_cancel (add_right_cancel (h.trans base.symm))
      simp [Set.indicator,z,Relations.nz_one z',same]
    by_cases z' : v e = 0
    · have h := val e j k ⟨Prod.ext (Relations.nz_one z) z',hj,hk⟩
      have same : w e = w i := add_right_cancel (add_right_cancel (h.trans base.symm))
      simp [Set.indicator,z',Relations.nz_one z,same]
    have h := val i j e ⟨hi,hj,Prod.ext (Relations.nz_one z) (Relations.nz_one z')⟩
    have same : w e = w i + w j :=
      (by decide : ∀ a b c : 𝔽₂, a+b+c = 0 → c = a+b) _ _ _ h
    simp [Set.indicator,Relations.nz_one z,Relations.nz_one z',same]
  exact nz (by rw [eq,map_add,map_smul,map_smul,hu,hv,smul_zero,smul_zero,add_zero])

end

section

open Shared.Terminal GraphicFrames

variable {E W D : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]
    [AddCommGroup D] [Module 𝔽₂ D] (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] D) (S : Set E) (A : Submodule 𝔽₂ D) (l : D →ₗ[𝔽₂] 𝔽₂)

private theorem hubLocalization_aux_planeContract (hq : ∀ x : E → 𝔽₂, support x ⊆ S → q x ∈ A)
    (hl : ∀ x, l (q x) = 0) (comp : Clique.Component (LinearMap.ker m) S)
    (u v : E → 𝔽₂) (hu : m u = 0) (hv : m v = 0)
    (sub : support u ∪ support v ⊆ S)
    (basis : ∀ x ∈ LinearMap.ker m, support x ⊆ support u ∪ support v →
      ∃ a b : 𝔽₂, x = a • u + b • v)
    (types : ∃ i j k, ThreeTypes u v i j k)
    (a b c : D) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (la : l a = 1) (lb : l b = 1) (lc : l c = 1)
    (qu : q u = a+c) (qv : q v = b+c)
    (y : W) (mem : y ∈ (only S).map m) :
    ∃ C, hubLocalization_aux_contract m q S A l {a,b,c} C ∧ (y ≠ 0 → l (C y) = 1) := by
  obtain ⟨J,keep,inc,span,free,pivot⟩ := hubLocalization_aux_adapt m comp sub y mem
  obtain ⟨i,j,k,typ⟩ := types
  have pick : ∃ i j k, ThreeTypes u v i j k ∧ (y ≠ 0 →
      ∃ x : E → 𝔽₂, support x ⊆ J ∧ m x = y ∧ x i + x j + x k = 1) := by
    by_cases zero : y = 0
    · exact ⟨i,j,k,typ,fun h ↦ (h zero).elim⟩
    have live : i ∈ support u := by simp [show u i = 1 from (Prod.mk.inj typ.1).1]
    obtain ⟨x,sx,eq,nz⟩ := pivot ⟨i,.inl live⟩ zero
    obtain ⟨a,b,c,h,val⟩ := hubLocalization_aux_odd m typ hu hv x nz
    exact ⟨a,b,c,h,fun _ ↦ ⟨x,sx,eq,val⟩⟩
  obtain ⟨i,j,k,⟨hi,hj,hk⟩,choice⟩ := pick
  obtain ⟨ui,vi⟩ := Prod.mk.inj hi
  obtain ⟨uj,vj⟩ := Prod.mk.inj hj
  obtain ⟨uk,vk⟩ := Prod.mk.inj hk
  have ij : i ≠ j := by rintro rfl; exact one_ne_zero (ui.symm.trans uj)
  have ik : i ≠ k := by rintro rfl; exact zero_ne_one (vi.symm.trans vk)
  have jk : j ≠ k := by rintro rfl; exact zero_ne_one (uj.symm.trans uk)
  let r : (E → 𝔽₂) →ₗ[𝔽₂] D :=
    (LinearMap.proj i).smulRight a + (LinearMap.proj j).smulRight b + (LinearMap.proj k).smulRight c
  have val (x) : r x = x i • a + x j • b + x k • c := rfl
  have charge (x) : l (r x) = x i + x j + x k := by
    rw [val,map_add,map_add,map_smul,map_smul,map_smul,la,lb,lc]
    simp
  have read (x) (hx : x ∈ LinearMap.ker m) (s : support x ⊆ J) : q x = r x := by
    obtain ⟨a,b,rfl⟩ := basis x hx (free x hx s)
    have ru : r u = q u := by simp [val,ui,uj,uk,qu]
    have rv : r v = q v := by simp [val,vi,vj,vk,qv]
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,ru,rv]
  have pin (x : E → 𝔽₂) (_ : support x ⊆ J) (zero : l (r x) = 0) :
      ∃ z ∈ LinearMap.ker m, support z ⊆ J ∧ ∀ e, r (hubLocalization_aux_unit e) ≠ 0 → z e = x e := by
    rw [charge] at zero
    refine ⟨x i • u + x j • v,LinearMap.mem_ker.mpr (by simp [hu,hv]),?_,?_⟩
    · intro e he
      apply keep
      by_contra h
      have zu : u e = 0 := by_contra fun nz ↦ h (.inl nz)
      have zv : v e = 0 := by_contra fun nz ↦ h (.inr nz)
      exact he (by simp [zu,zv])
    intro e he
    by_cases ei : i = e
    · subst e; simp [ui,vi]
    by_cases ej : j = e
    · subst e; simp [uj,vj]
    by_cases ek : k = e
    · subst e
      simpa [uk,vk] using
        (by decide : ∀ a b c : 𝔽₂, a+b+c = 0 → a+b = c) _ _ _ zero
    exact (he (by simp [val,hubLocalization_aux_unit,Pi.single_eq_of_ne ei,Pi.single_eq_of_ne ej,
      Pi.single_eq_of_ne ek])).elim
  have slots : ∀ d ∈ ({a,b,c} : Set D), ∃ e ∈ J, r (hubLocalization_aux_unit e) = d := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨i,keep (.inl (by simp [ui])),by simp [val,hubLocalization_aux_unit,ij.symm,ik.symm]⟩
    · exact ⟨j,keep (.inr (by simp [vj])),by simp [val,hubLocalization_aux_unit,ij,jk.symm]⟩
    exact ⟨k,keep (.inl (by simp [uk])),by simp [val,hubLocalization_aux_unit,ik,jk]⟩
  obtain ⟨C,ok,value⟩ := hubLocalization_aux_contractOfSlots m q S A l {a,b,c} hq hl inc span r
    (fun x ↦ A.add_mem (A.add_mem (A.smul_mem (x i) ha) (A.smul_mem (x j) hb))
      (A.smul_mem (x k) hc)) read pin slots
  refine ⟨C,ok,?_⟩
  intro hy
  obtain ⟨x,hx,rfl,eq⟩ := choice hy
  rw [value x hx,map_sub,hl,charge,eq]
  decide

end

section

open Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

abbrev hubLocalization_aux_nodes := Nodes H.T

abbrev hubLocalization_aux_base := (hubLocalization_aux_nodes H → 𝔽₂) × Cliques.Bits H.a

abbrev hubLocalization_aux_pr := ∀ j, Cliques.Bits (H.dim j)

abbrev hubLocalization_aux_correction := hubLocalization_aux_pr H →ₗ[𝔽₂] hubLocalization_aux_base H

def hubLocalization_aux_public : hubLocalization_aux_ambient H →ₗ[𝔽₂] hubLocalization_aux_base H where
  toFun z := (Sum.elim z.1.1 (fun _ ↦ 0),z.1.2)
  map_add' _ _ := Prod.ext (by ext x; cases x <;> simp) rfl
  map_smul' _ _ := Prod.ext (by ext x; cases x <;> simp) rfl

abbrev hubLocalization_aux_q := (hubLocalization_aux_public H).comp (combination H.column)

abbrev hubLocalization_aux_m := combination H.priv

abbrev hubLocalization_aux_fiberOf (j : H.C) := H.component ⁻¹' {j}

abbrev hubLocalization_aux_part (j : H.C) := (only (hubLocalization_aux_fiberOf H j)).map (hubLocalization_aux_m H)

abbrev hubLocalization_aux_starType := {b // (H.T b).ncard = 3}

def hubLocalization_aux_area (j : H.C) : Set (hubLocalization_aux_nodes H) :=
  Sum.inl '' H.contact j ∪ Sum.inr '' {b : hubLocalization_aux_starType H | H.group j = some b.val}

def hubLocalization_aux_site (j : H.C) : Set (hubLocalization_aux_nodes H) :=
  if ∃ b : hubLocalization_aux_starType H, H.group j = some b.val then
    Sum.inr '' {b : hubLocalization_aux_starType H | H.group j = some b.val}
  else Sum.inl '' H.contact j

def hubLocalization_aux_allowed (S : Set (hubLocalization_aux_nodes H)) : Submodule 𝔽₂ (hubLocalization_aux_base H) where
  carrier := {z | support z.1 ⊆ S ∧ (∑ v, z.1 v) + H.parity z.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    refine ⟨(support_add a.1 b.1).trans (Set.union_subset ha hb),?_⟩
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,map_add]
    rw [add_add_add_comm,h,h',zero_add]
  smul_mem' := by
    intro a b hb
    rcases (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) a with rfl|rfl
    · simp
    rwa [one_smul]

def hubLocalization_aux_coord (x : hubLocalization_aux_nodes H) : hubLocalization_aux_base H →ₗ[𝔽₂] 𝔽₂ :=
  (LinearMap.proj x).comp (LinearMap.fst _ _ _)

def hubLocalization_aux_center : hubLocalization_aux_base H →ₗ[𝔽₂] 𝔽₂ :=
  ∑ b : hubLocalization_aux_starType H, hubLocalization_aux_coord H (.inr b)

def hubLocalization_aux_wire (u v : hubLocalization_aux_nodes H) : hubLocalization_aux_base H := (Cliques.pair u v,0)

def hubLocalization_aux_edges (b : H.B) : Set (hubLocalization_aux_base H) :=
  if h : (H.T b).ncard = 3 then
    (fun u ↦ hubLocalization_aux_wire H (.inl u) (.inr ⟨b,h⟩)) '' H.T b
  else {d | ∃ u v, u ≠ v ∧ H.T b = {u,v} ∧ d = hubLocalization_aux_wire H (.inl u) (.inl v)}

def hubLocalization_aux_ok (j : H.C) (C : hubLocalization_aux_correction H) : Prop :=
  hubLocalization_aux_contract (hubLocalization_aux_m H) (hubLocalization_aux_q H) (hubLocalization_aux_fiberOf H j) (hubLocalization_aux_allowed H (hubLocalization_aux_area H j)) (hubLocalization_aux_center H)
    {w | ∃ b, H.group j = some b ∧ w ∈ hubLocalization_aux_edges H b} C

private theorem hubLocalization_aux_allowedAt {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (j : H.C) (x : E → 𝔽₂) (supp : support x ⊆ hubLocalization_aux_fiberOf H j) :
    hubLocalization_aux_q H x ∈ hubLocalization_aux_allowed H (hubLocalization_aux_area H j) := by
  change hubLocalization_aux_public H (combination H.column x) ∈ _
  rw [largeCliquesForceGraphicFrame_aux_value,map_sum]
  refine Submodule.sum_mem _ ?_
  intro e he
  have eq : H.component e = j := supp (Finset.mem_filter.mp he).2
  have sub := pres.2.2.2.2.2.1 e
  rw [eq] at sub
  constructor
  · rintro (u|b) h
    · exact .inl ⟨u,sub h,rfl⟩
    exact (h rfl).elim
  change (∑ v : hubLocalization_aux_nodes H, Sum.elim (H.column e).1.1 (fun _ ↦ (0 : 𝔽₂)) v) +
    H.parity (H.column e).1.2 = 0
  simpa [Fintype.sum_sum_type] using pres.2.2.2.2.2.2 e

private theorem hubLocalization_aux_qZero (x) : hubLocalization_aux_center H (hubLocalization_aux_q H x) = 0 := by
  rw [hubLocalization_aux_center,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

omit [Fintype E] in
private theorem hubLocalization_aux_wireAllowed {S : Set (hubLocalization_aux_nodes H)} {u v} (hu : u ∈ S) (hv : v ∈ S) :
    hubLocalization_aux_wire H u v ∈ hubLocalization_aux_allowed H S := by
  constructor
  · intro x hx
    rcases Relations.mem_pair.mp hx with h|h
    · exact h.1.symm ▸ hu
    exact h.1.symm ▸ hv
  simpa [hubLocalization_aux_wire,Cliques.pair,Finset.sum_add_distrib] using
    (by decide : (1 : 𝔽₂) + 1 = 0)

omit [Fintype E] in
private theorem hubLocalization_aux_centerArm (b : hubLocalization_aux_starType H) (u : H.O) :
    hubLocalization_aux_center H (hubLocalization_aux_wire H (.inl u) (.inr b)) = 1 := by
  simp [hubLocalization_aux_center,hubLocalization_aux_coord,hubLocalization_aux_wire,Cliques.pair,LinearMap.sum_apply,Pi.single_apply]

theorem hubLocalization_aux_siteEq {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {j : H.C} {b : H.B} (tag : H.group j = some b) :
    H.contact j = H.T b := by
  obtain ⟨i,one⟩ := std.2.2.2.2 b
  refine Set.Subset.antisymm (fun _ h ↦ ⟨j,tag,h⟩) ?_
  rintro _ ⟨k,hk,h⟩
  exact ((one _).mp hk).trans ((one _).mp tag).symm ▸ h

end

section

open Shared.Terminal GraphicFrames

variable {E : Type} [Fintype E] (H : Hub E)

private theorem hubLocalization_aux_starSlots {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (j : H.C) (b : hubLocalization_aux_starType H) (tag : H.group j = some b.val) (star : H.Star b.val)
    {u v w : H.O} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (three : H.T b.val = {u,v,w}) :
    ∃ x y : E → 𝔽₂, hubLocalization_aux_m H x = 0 ∧ hubLocalization_aux_m H y = 0 ∧
      support x ∪ support y ⊆ hubLocalization_aux_fiberOf H j ∧
      (∀ z ∈ LinearMap.ker (hubLocalization_aux_m H), support z ⊆ support x ∪ support y →
        ∃ a c : 𝔽₂, z = a • x + c • y) ∧
      (∃ i j k, ThreeTypes x y i j k) ∧
      hubLocalization_aux_q H x = hubLocalization_aux_wire H (.inl u) (.inr b) + hubLocalization_aux_wire H (.inl w) (.inr b) ∧
      hubLocalization_aux_q H y = hubLocalization_aux_wire H (.inl v) (.inr b) + hubLocalization_aux_wire H (.inl w) (.inr b) := by
  let X := largeCliquesForceGraphicFrame_aux_on H j
  let f := largeCliquesForceGraphicFrame_aux_public H
  obtain ⟨c,one,read⟩ := star
  obtain rfl := (one j).mp tag
  have same : Clique.contacts X f = H.T b.val := (largeCliquesForceGraphicFrame_aux_contact H j).trans (hubLocalization_aux_siteEq H std tag)
  have value (z) (hz : z ∈ X) :
      f z ∈ ev H.O ∧ (combination H.column z).1.2 = 0 := by
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    have h := (read (f z) (combination H.column z).1.2).mp
      ⟨Finset.univ.filter (fun e ↦ z e ≠ 0),⟨fun _ he ↦ sub (Finset.mem_filter.mp he).2,
        (largeCliquesForceGraphicFrame_aux_value _ _).symm.trans (LinearMap.mem_ker.mp mem)⟩,
        congrArg Prod.fst (largeCliquesForceGraphicFrame_aux_value H.column z).symm⟩
    exact ⟨h.1,h.2.2⟩
  have even (z) (hz : z ∈ X) : ∑ i, f z i = 0 := by
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp (value z hz).1
  have small : (Clique.contacts X f).ncard ≤ 3 := (congrArg Set.ncard same).trans_le b.property.le
  have comp := largeCliquesForceGraphicFrame_aux_connected H std.1 j
  obtain ⟨rank,_,pairs⟩ := Clique.contactPairs _ _ comp f even small
  have hu : u ∈ Clique.contacts X f := by simp [same,three]
  have hv : v ∈ Clique.contacts X f := by simp [same,three]
  have hw : w ∈ Clique.contacts X f := by simp [same,three]
  obtain ⟨x,ex,fx⟩ := pairs u hu w hw uw
  obtain ⟨z,ez,fz⟩ := pairs v hv w hw vw
  have nz : f x ≠ 0 := fun h ↦ gainBalancingAtLargeCliqueModel_aux_pairLeaf uw (congrFun (fx.symm.trans h) u)
  obtain ⟨P,_,sec⟩ := Clique.findSection _ _ comp f rank x ex nz
  have mem : Relations.pair v w ∈ (Pair.onSet X P).map f :=
    sec.equal.ge ⟨z,ez.1,fz⟩
  obtain ⟨y,hy,fy⟩ := mem
  have hx : x ∈ Pair.onSet X P := sec.kept
  have mx := (Pair.mem_onSet.mp hx).1
  have my := (Pair.mem_onSet.mp hy).1
  have xu : f x u = 1 := by simp [fx,Relations.pair,uw]
  have xv : f x v = 0 := by simp [fx,Relations.pair,uv.symm,vw]
  have yu : f y u = 0 := by simp [fy,Relations.pair,uv,uw]
  have yv : f y v = 1 := by simp [fy,Relations.pair,vw]
  have arm (a) (s) (hs : s ∈ X) (eq : f s = Relations.pair a w) :
      hubLocalization_aux_q H s = hubLocalization_aux_wire H (.inl a) (.inr b) + hubLocalization_aux_wire H (.inl w) (.inr b) := by
    apply Prod.ext
    · change Sum.elim (f s) (fun _ ↦ 0) = Cliques.pair _ _ + Cliques.pair _ _
      rw [eq]
      funext t
      cases t with
      | inl i => simp [Relations.pair,Cliques.pair,Pi.single_apply]
      | inr i =>
        by_cases e : i = b <;> simp [Relations.pair,Cliques.pair,e,
          CharTwo.add_self_eq_zero]
    exact (value s hs).2.trans (add_zero _).symm
  refine ⟨x,y,(Pair.mem_onSet.mp mx).1,(Pair.mem_onSet.mp my).1,
    Set.union_subset (Pair.mem_onSet.mp mx).2 (Pair.mem_onSet.mp my).2,?_,?_,
    arm _ x mx fx,arm _ y my fy⟩
  · intro z hz sz
    let U := Pair.onSet X P
    have big := Set.union_subset (Pair.mem_onSet.mp hx).2 (Pair.mem_onSet.mp hy).2
    have inside := Set.union_subset (Pair.mem_onSet.mp mx).2 (Pair.mem_onSet.mp my).2
    have zU : z ∈ U := Pair.mem_onSet.mpr ⟨Pair.mem_onSet.mpr ⟨hz,sz.trans inside⟩,sz.trans big⟩
    let t := z - (f z u • x + f z v • y)
    have ht : t ∈ U := U.sub_mem zU (U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy))
    have mt := (Pair.mem_onSet.mp ht).1
    have off (i) (ne : i ≠ w) : f t i = 0 := by
      by_contra hit
      have live : i ∈ Clique.contacts X f := ⟨_,⟨t,mt,rfl⟩,hit⟩
      rw [same,three] at live
      rcases live with rfl|rfl|rfl
      · exact hit (by simp [t,xu,yu])
      · exact hit (by simp [t,xv,yv])
      exact ne rfl
    refine ⟨f z u,f z v,sub_eq_zero.mp (sec.faithful t ht ?_)⟩
    funext i
    by_cases h : i = w
    · subst i
      exact (Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun j _ e ↦ off j e)).symm.trans
        (even t mt)
    exact off i h
  obtain ⟨i,_,hi⟩ := sec.slot u hu
  obtain ⟨j,_,hj⟩ := sec.slot v hv
  obtain ⟨k,_,hk⟩ := sec.slot w hw
  refine ⟨i,j,k,Prod.ext ((hi _ hx).trans xu) ((hi _ hy).trans yu),
    Prod.ext ((hj _ hx).trans xv) ((hj _ hy).trans yv),?_⟩
  rw [hk _ hx,hk _ hy,fx,fy]
  simp [Relations.pair,uw.symm,vw.symm]

end

section

open Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

private theorem hubLocalization_aux_starChoice {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (j : H.C) (b : hubLocalization_aux_starType H) (tag : H.group j = some b.val) (star : H.Star b.val)
    (y) (mem : y ∈ hubLocalization_aux_part H j) :
    ∃ C, hubLocalization_aux_ok H j C ∧ (y ≠ 0 → (C y).1 (.inr b) = 1) := by
  obtain ⟨u,v,w,uv,uw,vw,three⟩ := Set.ncard_eq_three.mp b.property
  obtain ⟨x,z,hx,hz,sub,basis,types,ex,ez⟩ := hubLocalization_aux_starSlots H std j b tag star uv uw vw three
  let arm := fun a ↦ hubLocalization_aux_wire H (.inl a) (.inr b)
  have inside (a) (ha : a ∈ H.T b.val) : arm a ∈ hubLocalization_aux_allowed H (hubLocalization_aux_area H j) :=
    hubLocalization_aux_wireAllowed H (.inl ⟨a,(hubLocalization_aux_siteEq H std tag).ge ha,rfl⟩) (.inr ⟨b,tag,rfl⟩)
  obtain ⟨C,⟨safe,pin,slot⟩,odd⟩ := hubLocalization_aux_planeContract (hubLocalization_aux_m H) (hubLocalization_aux_q H) (hubLocalization_aux_fiberOf H j)
    (hubLocalization_aux_allowed H (hubLocalization_aux_area H j)) (hubLocalization_aux_center H) (hubLocalization_aux_allowedAt H std.1 j) (hubLocalization_aux_qZero H)
    (largeCliquesForceGraphicFrame_aux_connected H std.1 j) x z hx hz sub basis types (arm u) (arm v) (arm w)
    (inside u (by simp [three])) (inside v (by simp [three])) (inside w (by simp [three]))
    (hubLocalization_aux_centerArm H b u) (hubLocalization_aux_centerArm H b v) (hubLocalization_aux_centerArm H b w) ex ez y mem
  refine ⟨C,⟨safe,pin,?_⟩,?_⟩
  · rintro d ⟨a,ha,h⟩
    have eq := Option.some.inj (ha.symm.trans tag)
    subst a
    rw [hubLocalization_aux_edges,dite_eq_left b.property] at h
    obtain ⟨a,ha,rfl⟩ := h
    apply slot
    rw [three] at ha
    rcases ha with rfl|rfl|rfl <;> simp [arm]
  intro ne
  have h := odd ne
  rw [hubLocalization_aux_center,LinearMap.sum_apply,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)] at h
  · exact h
  intro a _ diff
  by_contra nz
  have hit : Sum.inr a ∈ hubLocalization_aux_area H j := (safe y mem).1 nz
  rcases hit with ⟨_,_,e⟩|⟨c,hc,e⟩
  · exact Sum.inl_ne_inr e
  exact diff ((Sum.inr.inj e).symm.trans (Subtype.ext (Option.some.inj (hc.symm.trans tag))))

private theorem hubLocalization_aux_shortChoice {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (j : H.C) (b : H.B) (tag : H.group j = some b) (few : (H.T b).ncard ≠ 3)
    (u : H.O) (hu : u ∈ H.contact j) (y) (mem : y ∈ hubLocalization_aux_part H j) (t : 𝔽₂) :
    ∃ C, hubLocalization_aux_ok H j C ∧ (y ≠ 0 → (C y).1 (.inl u) = t) := by
  let X := largeCliquesForceGraphicFrame_aux_on H j
  have comp := largeCliquesForceGraphicFrame_aux_connected H std.1 j
  have existsWord : ∃ w, Pair.Elementary X w ∧ (hubLocalization_aux_q H w).1 (.inl u) = 1 ∧
      ∀ d ∈ hubLocalization_aux_edges H b, d = hubLocalization_aux_q H w := by
    rcases std.2.1.2.1 b with one|⟨a,c,ne,ends,read,_⟩|⟨eq,_⟩
    · have hit : u ∈ Clique.contacts X (largeCliquesForceGraphicFrame_aux_public H) := (largeCliquesForceGraphicFrame_aux_contact H j).ge hu
      obtain ⟨_,⟨x,hx,rfl⟩,nz⟩ := hit
      let f := (LinearMap.proj u).comp (largeCliquesForceGraphicFrame_aux_public H)
      obtain ⟨w,hw,h,_⟩ := Clique.together _ _ comp f f ⟨x,hx,nz⟩ ⟨x,hx,nz⟩
      refine ⟨w,hw,Relations.nz_one h,?_⟩
      intro d hd
      rw [hubLocalization_aux_edges,dite_eq_right few] at hd
      obtain ⟨a,c,ne,e,_⟩ := hd
      rw [e,Set.ncard_pair ne] at one
      contradiction
    · obtain ⟨i,S,hi,⟨dep,ne',minimal⟩,eq⟩ := read
      obtain ⟨j',same⟩ := std.2.2.2.2 b
      have ident := ((same _).mp tag).trans ((same _).mp hi).symm
      subst j
      let w := (S : Set E).indicator (1 : E → 𝔽₂)
      have sw : support w = (S : Set E) := by ext; simp [w]
      have hw : w ∈ X := by
        refine Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr ?_,?_⟩
        · rw [largeCliquesForceGraphicFrame_aux_value]
          simpa [w,Set.indicator] using dep.2
        rw [sw]
        exact fun e h ↦ dep.1 e h
      have elementary : Pair.Elementary X w := by
        obtain ⟨e,he⟩ := ne'
        refine ⟨hw,fun h ↦ by simpa [w,he,Set.indicator] using congrFun h e,?_⟩
        intro z hz nz sub
        rw [sw] at sub ⊢
        let T := Finset.univ.filter (fun i ↦ z i ≠ 0)
        have iff (i) : i ∈ T ↔ i ∈ support z := by simp [T]
        obtain ⟨mem,loc⟩ := Pair.mem_onSet.mp hz
        obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
        have rel : Dependency H.component H.priv i T :=
          ⟨fun i hi ↦ loc ((iff _).mp hi),(largeCliquesForceGraphicFrame_aux_value _ _).symm.trans (LinearMap.mem_ker.mp mem)⟩
        exact fun k hk ↦ by_contra fun no ↦ minimal T
          ⟨fun i hi ↦ sub ((iff i).mp hi),fun h ↦ no ((iff _).mp (h hk))⟩ ⟨a,(iff _).mpr ha⟩ rel
      have val : (combination H.column w).1 = (Cliques.pair a c,0) := by
        rw [largeCliquesForceGraphicFrame_aux_value,show Finset.univ.filter (fun i ↦ w i ≠ 0) = S by ext; simp [w]]
        exact eq
      have out : hubLocalization_aux_q H w = hubLocalization_aux_wire H (.inl a) (.inl c) := by
        apply Prod.ext
        · change Sum.elim (combination H.column w).1.1 (fun _ ↦ 0) = _
          rw [val]
          funext x
          cases x <;> simp [hubLocalization_aux_wire,Cliques.pair,Pi.single_apply]
        exact (congrArg Prod.snd val : (combination H.column w).1.2 = 0)
      refine ⟨w,elementary,?_,?_⟩
      · change (combination H.column w).1.1 u = 1
        rw [val]
        have live : u ∈ H.T b := ⟨i,hi,hu⟩
        rw [ends] at live
        rcases live with rfl|rfl <;> simp [Cliques.pair,ne,ne.symm]
      intro d hd
      rw [hubLocalization_aux_edges,dite_eq_right few] at hd
      obtain ⟨x,z,xz,eq',rfl⟩ := hd
      have same : Relations.pair x z = Relations.pair a c :=
        Relations.bits_equal (by rw [Relations.support_pair xz,Relations.support_pair ne,← ends,eq'])
      rw [out]
      rcases Clique.orient_pair ne same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact Prod.ext (add_comm ..) rfl
    exact (few eq).elim
  obtain ⟨w,el,one,all⟩ := existsWord
  obtain ⟨C,⟨safe,pin,slot⟩,change⟩ := hubLocalization_aux_vectorContract (hubLocalization_aux_m H) (hubLocalization_aux_q H) (hubLocalization_aux_fiberOf H j)
    (hubLocalization_aux_allowed H (hubLocalization_aux_area H j)) (hubLocalization_aux_allowedAt H std.1 j) comp w el y mem (hubLocalization_aux_coord H (.inl u)) one t
  refine ⟨C,⟨safe,fun _ h _ ↦ pin _ h rfl,?_⟩,change⟩
  rintro z ⟨i,h,live⟩
  obtain rfl := Option.some.inj (h.symm.trans tag)
  exact slot _ (all _ live)

end

section

open Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

omit [Fintype E] in
private theorem hubLocalization_aux_starGroup (G : H.Groups) (b : hubLocalization_aux_starType H) : H.Star b.val := by
  rcases G.2.1 b.val with h|⟨a,c,ne,eq,_⟩|h
  · rw [b.property] at h; contradiction
  · have e := b.property
    rw [eq,Set.ncard_pair ne] at e; contradiction
  exact h.2

theorem hubLocalization_aux_initialC {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (j : H.C) : ∃ C, hubLocalization_aux_ok H j C := by
  cases tag : H.group j with
  | none =>
    obtain ⟨C,loc,kill,_⟩ := hubLocalization_aux_simpleContract (hubLocalization_aux_m H) (hubLocalization_aux_q H) (hubLocalization_aux_fiberOf H j)
      (hubLocalization_aux_allowed H (hubLocalization_aux_area H j)) (hubLocalization_aux_allowedAt H std.1 j)
    refine ⟨C,loc,fun _ h _ ↦ kill _ h rfl,?_⟩
    simp [tag]
  | some b =>
    by_cases h : (H.T b).ncard = 3
    · obtain ⟨C,ok,_⟩ := hubLocalization_aux_starChoice H std j ⟨b,h⟩ tag
        (hubLocalization_aux_starGroup H std.2.1 ⟨b,h⟩) 0 (Submodule.zero_mem _)
      exact ⟨C,ok⟩
    obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr (show H.contact j ≠ ∅ from
      fun e ↦ by have k := (std.2.1.1 j).mpr e; simp [tag] at k)
    obtain ⟨C,ok,_⟩ := hubLocalization_aux_shortChoice H std j b tag h u hu 0 (Submodule.zero_mem _) 0
    exact ⟨C,ok⟩

theorem hubLocalization_aux_force {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (j : H.C) (y) (mem : y ∈ hubLocalization_aux_part H j) (nz : y ≠ 0) (v) (site : v ∈ hubLocalization_aux_site H j)
    (t : 𝔽₂) (odd : ∀ b, v = Sum.inr b → t = 1) :
    ∃ C, hubLocalization_aux_ok H j C ∧ (C y).1 v = t := by
  unfold hubLocalization_aux_site at site
  split_ifs at site with star
  · obtain ⟨b,tag,rfl⟩ := site
    obtain ⟨C,ok,val⟩ := hubLocalization_aux_starChoice H std j b tag (hubLocalization_aux_starGroup H std.2.1 b) y mem
    exact ⟨C,ok,(val nz).trans (odd b rfl).symm⟩
  obtain ⟨u,hu,rfl⟩ := site
  cases tag : H.group j with
  | none => rw [(std.2.1.1 j).mp tag] at hu; contradiction
  | some b =>
    obtain ⟨C,ok,val⟩ := hubLocalization_aux_shortChoice H std j b tag (fun e ↦ star ⟨⟨b,e⟩,tag⟩) u hu y mem t
    exact ⟨C,ok,val nz⟩

def hubLocalization_aux_isolate (j : H.C) : hubLocalization_aux_pr H →ₗ[𝔽₂] hubLocalization_aux_pr H where
  toFun z i := if i = j then z i else 0
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i = j <;> simp [h]

omit [Fintype E] in
theorem hubLocalization_aux_isolated (j : H.C) (y : hubLocalization_aux_pr H) :
    hubLocalization_aux_isolate H j y = 0 ↔ y j = 0 := by
  constructor
  · intro e
    simpa [hubLocalization_aux_isolate] using congrFun e j
  intro e
  funext i
  by_cases h : i = j
  · subst i; simp [hubLocalization_aux_isolate,e]
  simp [hubLocalization_aux_isolate,h]

theorem hubLocalization_aux_privateSum (x : E → 𝔽₂) :
    (combination H.column x).2 = hubLocalization_aux_m H x := by
  rw [hubLocalization_aux_m,largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum]
  rfl

theorem hubLocalization_aux_insidePart {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (z) (hz : z ∈ LinearMap.range (combination H.column)) (j : H.C) :
    hubLocalization_aux_isolate H j z.2 ∈ hubLocalization_aux_part H j := by
  obtain ⟨x,rfl⟩ := hz
  refine ⟨(hubLocalization_aux_fiberOf H j).indicator x,mem_only.mpr Set.support_indicator_subset,?_⟩
  funext i
  rw [hubLocalization_aux_privateSum]
  exact largeCliquesForceGraphicFrame_aux_blockSum H pres x {j} i

def hubLocalization_aux_contractMap (C : ∀ _ : H.C, hubLocalization_aux_correction H) : hubLocalization_aux_ambient H →ₗ[𝔽₂] hubLocalization_aux_base H :=
  hubLocalization_aux_public H - ∑ j, (C j).comp ((hubLocalization_aux_isolate H j).comp (LinearMap.snd _ _ _))

omit [Fintype E] in
theorem hubLocalization_aux_formula (C : ∀ _ : H.C, hubLocalization_aux_correction H) (z) :
    hubLocalization_aux_contractMap H C z = hubLocalization_aux_public H z - ∑ j, C j (hubLocalization_aux_isolate H j z.2) := by
  simp [hubLocalization_aux_contractMap,LinearMap.sum_apply]

theorem hubLocalization_aux_reduced {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (C : ∀ _ : H.C, hubLocalization_aux_correction H) (e : E) (j : H.C) (eq : H.component e = j) :
    hubLocalization_aux_contractMap H C (H.column e) = hubLocalization_aux_q H (hubLocalization_aux_unit e) - C j (hubLocalization_aux_m H (hubLocalization_aux_unit e)) := by
  rw [hubLocalization_aux_formula,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have id : hubLocalization_aux_isolate H j (H.column e).2 = H.priv e := by
      funext i
      change (if i = j then H.priv e i else 0) = _
      split
      · rfl
      exact (pres.2.2.2.2.1 e i (by grind)).symm
    rw [id,hubLocalization_aux_q,hubLocalization_aux_m,LinearMap.comp_apply,hubLocalization_aux_unit,combination_single,combination_single]
  intro i _ ne
  rw [(hubLocalization_aux_isolated H i (H.column e).2).mpr (pres.2.2.2.2.1 e i (by grind)),map_zero]

theorem hubLocalization_aux_localValue {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    {C : ∀ _ : H.C, hubLocalization_aux_correction H} (ok : ∀ j, hubLocalization_aux_ok H j (C j)) (e : E) :
    hubLocalization_aux_contractMap H C (H.column e) ∈ hubLocalization_aux_allowed H (hubLocalization_aux_area H (H.component e)) := by
  have supp : support (hubLocalization_aux_unit e) ⊆ hubLocalization_aux_fiberOf H (H.component e) := by simp [hubLocalization_aux_unit,hubLocalization_aux_fiberOf]
  rw [hubLocalization_aux_reduced H pres C e _ rfl]
  exact Submodule.sub_mem _ (hubLocalization_aux_allowedAt H pres _ _ supp)
    ((ok _).1 _ ⟨_,mem_only.mpr supp,rfl⟩)

theorem hubLocalization_aux_centerAt {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {C : ∀ _ : H.C, hubLocalization_aux_correction H} (ok : ∀ j, hubLocalization_aux_ok H j (C j))
    (z) (hz : z ∈ LinearMap.range (combination H.column)) (j : H.C)
    (b : hubLocalization_aux_starType H) (tag : H.group j = some b.val) :
    (hubLocalization_aux_contractMap H C z).1 (.inr b) = 0 - (C j (hubLocalization_aux_isolate H j z.2)).1 (.inr b) := by
  rw [hubLocalization_aux_formula,Prod.fst_sub,Prod.fst_sum,Pi.sub_apply,Finset.sum_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rfl
  intro i _ ne
  by_contra h
  have hit : Sum.inr b ∈ hubLocalization_aux_area H i := ((ok i).1 _ (hubLocalization_aux_insidePart H std.1 z hz i)).1 h
  rcases hit with ⟨_,_,e⟩|⟨a,ha,e⟩
  · exact Sum.inl_ne_inr e
  obtain rfl := Sum.inr.inj e
  obtain ⟨r,one⟩ := std.2.2.2.2 a.val
  exact ne (((one i).mp ha).trans ((one j).mp tag).symm)

end
end GroupOptimization.DeltaModularIP
end

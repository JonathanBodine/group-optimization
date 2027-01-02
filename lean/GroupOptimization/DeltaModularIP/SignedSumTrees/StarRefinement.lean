import GroupOptimization.DeltaModularIP.SignedSumTrees.StarRefinement.BlocksAgree

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section StarAlgorithm

private def starRefinement_aux_post (n : ℕ) (S : SignedTree) (out : Value) : Prop :=
  ∃ T : StarRefinement.SumTree, out = S.compactEncoding n (starRefinement_aux_out S T) ∧ T.proper n ∧
    (∃ seen, StarRefinement.Refinement n (starRefinement_aux_tree S) T seen ∧
      Relation.ReflTransGen (starRefinement_aux_event n (starRefinement_aux_tree S))
        (starRefinement_aux_tree S) T) ∧
    (starRefinement_aux_out S T).bags.length ≤ S.bags.length + 2 * S.t₀

private theorem starRefinement_aux_moveCount {n : ℕ} (p : starRefinement_aux_names n)
    (T : StarRefinement.SumTree) :
    (starRefinement_aux_moveTree p T).triangleIncidences = T.triangleIncidences := by
  have cg : StarRefinement.Bag.isCographic ∘ starRefinement_aux_moveBag p =
      StarRefinement.Bag.isCographic := by
    funext b
    simp only [Function.comp_apply,StarRefinement.Bag.isCographic,starRefinement_aux_moveBag]
    cases b.rep <;> rfl
  unfold StarRefinement.SumTree.triangleIncidences starRefinement_aux_moveTree
  simp only [List.filter_map,cg,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [Function.comp_apply,List.countP_map]
  apply congrArg (fun f ↦ T.links.countP f)
  funext l
  apply Bool.eq_iff_iff.mpr
  simp [starRefinement_aux_moveLink,starRefinement_aux_moveBag]

/-- Read back the whole sequence of substitutions in the source names. At each split
the correspondence is extended on the newly allocated blocks. -/
private theorem starRefinement_aux_pullBack {n : ℕ} {S R : SignedTree}
    (p : starRefinement_aux_names n) (hs : S.Valid n false)
    (he : starRefinement_aux_nameTree p R = S) (hr : R.Valid n false)
    {T : StarRefinement.SumTree} (ht : T.proper n)
    (cert : ∃ seen, StarRefinement.Refinement n (starRefinement_aux_tree R) T seen ∧
      Relation.ReflTransGen (starRefinement_aux_event n (starRefinement_aux_tree R))
        (starRefinement_aux_tree R) T) :
    starRefinement_aux_post n S (R.compactEncoding n (starRefinement_aux_out R T)) := by
  obtain ⟨seen,spec,steps⟩ := cert
  have init := starRefinement_aux_proper hr
  have orig := starRefinement_aux_proper hs
  obtain ⟨q,agree,path⟩ := starRefinement_aux_moveEvents p init steps
  have hq := (starRefinement_aux_sourceAgree p hr.1 agree).trans he
  have tree : starRefinement_aux_moveTree p (starRefinement_aux_tree R) =
      starRefinement_aux_tree S := (starRefinement_aux_moveSource p R).symm.trans (congrArg _ he)
  have tree' : starRefinement_aux_moveTree q (starRefinement_aux_tree R) =
      starRefinement_aux_tree S := (starRefinement_aux_moveSource q R).symm.trans (congrArg _ hq)
  rw [tree] at path
  have stars := starRefinement_aux_moveStars q spec.1
  rw [tree'] at stars
  have zero (z : (starRefinement_aux_tree S).triangleIncidences = 0) :
      starRefinement_aux_moveTree q T = starRefinement_aux_tree S := by
    rw [← tree', starRefinement_aux_moveCount] at z
    rw [spec.2.2.1 z,tree']
  obtain ⟨_,s,j,hist,bound⟩ := starRefinement_aux_recordHistory orig path
  have ref := hist.refinement orig.1 orig.2.1 stars zero ((Nat.le_add_right ..).trans bound)
  refine ⟨_,?_,starRefinement_aux_moveProper q ht,⟨_,ref,path⟩,?_⟩
  · have eq := starRefinement_aux_compactEq q R (starRefinement_aux_out R T)
    rw [← starRefinement_aux_moveOut q hr.1, hq] at eq
    exact eq.symm
  · obtain ⟨s,le,_,bd,_⟩ := ref.2.2.2
    rw [starRefinement_aux_marks] at le
    simp only [starRefinement_aux_out,starRefinement_aux_tree,List.length_map] at bd ⊢
    omega

private theorem starRefinement_aux_program :
    ∃ (q : Program) (d e : ℕ), ∀ {n : ℕ} (S : SignedTree),
      S.Valid n false → BitRun q d e (S.inputSize n) (S.compactEncoding n S)
        (starRefinement_aux_post n S) := by
  let N := fun i : starRefinement_aux_instance ↦ i.S.inputSize i.n
  let input := fun i : starRefinement_aux_instance ↦ i.S.compactEncoding i.n i.S
  choose p eq using fun i : starRefinement_aux_instance ↦ starRefinement_aux_renameInput i.valid.1
  let R := fun i : starRefinement_aux_instance ↦ starRefinement_aux_nameTree (p i) i.S
  have valid (i) : (R i).Valid i.n false := starRefinement_aux_nameValid (p i) i.valid
  have size : Time N (fun i ↦ (input i).words) :=
    ((GroupSFM.Machine.Small.const 200).mul ((GroupSFM.Machine.Small.base.add (.const 1)).pow 3)).mono
      fun i ↦ starRefinement_aux_numberBound i.S i.n
  have words : Time N (fun i ↦ (start (input i)).words) :=
    ((GroupSFM.Machine.Small.const 4).add size).add (.const 1)
  let E := Certificates.make N (fun i ↦ start (input i)) words
  have arg : Certificates.Act E (fun i ↦ start (input i)) :=
    Certificates.Act.arg (a := fun _ ↦ .pair (.idx 1) (.rat 1)) (b' := input) E rfl
  have src : Seed.SP E (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (input i)) := Seed.Run.arg E
  have encoded : Seed.SP E (fun i ↦ (R i).encode i.n) := src.snd.congr fun i ↦ (eq i).symm
  obtain ⟨T,fields,spec⟩ := starRefinement_aux_numbers (S := R)
    (n := starRefinement_aux_instance.n) encoded valid
  have raw := starRefinement_aux_readTree (S := R) (T := T)
    (n := starRefinement_aux_instance.n) src.fst.snd encoded valid fields
    (fun i ↦ (spec i).2.choose_spec.1.1)
  have code := starRefinement_aux_compact (S := R) (n := starRefinement_aux_instance.n)
    (U := fun i ↦ starRefinement_aux_out (R i) (T i)) encoded raw
  obtain ⟨_,hr⟩ := Seed.Integral.discrete (fun _ ↦ rfl) code
  have seed : Certificates.Act E (fun _ ↦ .pair (.idx 1) (.rat 1)) :=
    Certificates.Act.fst (b' := input) arg
  have unit := Certificates.Act.fst (a := fun _ ↦ .idx 1) (b' := fun _ ↦ .rat 1) seed
  obtain ⟨_,hp⟩ := (unit.pair unit).pair arg
  let out := fun i ↦ (R i).compactEncoding i.n (starRefinement_aux_out (R i) (T i))
  have act : Certificates.Act E out := ⟨_,hp.comp hr⟩
  have result (i : starRefinement_aux_instance) : starRefinement_aux_post i.n i.S (out i) :=
    starRefinement_aux_pullBack (R := R i) (starRefinement_aux_inv (p i)) i.valid
      (starRefinement_aux_cancelTree _ _) (valid i) (spec i).1 (spec i).2
  obtain ⟨q,d,e,hq⟩ := Certificates.Act.finish (N := N) (src := fun i ↦ start (input i))
    (h := words) (accept := fun i ↦ starRefinement_aux_post i.n i.S) act result
  refine ⟨.code q,d,e,?_⟩
  intro n S hs
  obtain ⟨t,y,run,calls,time,bits,h⟩ := (strongRun_code (input := S.compactEncoding n S)
    (s := S.inputSize n) (accept := starRefinement_aux_post n S)).mpr (hq ⟨n,S,hs⟩)
  exact ⟨t,y,run,calls,time.trans (Nat.pow_le_pow_left (by omega) _),bits,h⟩

end StarAlgorithm

section StarOutput

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ}

private theorem starRefinement_aux_backPath (ls : List StarRefinement.Link) (a b : ℕ) :
    joined (ls.map starRefinement_aux_back) a b ↔ StarRefinement.joined ls a b := by
  unfold joined StarRefinement.joined
  simp only [List.mem_map,exists_exists_and_eq_and,starRefinement_aux_back]

private theorem starRefinement_aux_backDrop (ls : List StarRefinement.Link) (j a b : ℕ) :
    joined ((ls.map starRefinement_aux_back).filter fun l ↦ l.id != j) a b ↔
      StarRefinement.joined (ls.filter fun l ↦ l.id != j) a b := by
  rw [List.filter_map]
  exact starRefinement_aux_backPath _ _ _

private theorem starRefinement_aux_backKeys (ls : List StarRefinement.Link) :
    (ls.map starRefinement_aux_back).flatMap Link.keys = ls.flatMap StarRefinement.Link.keys := by
  rw [List.flatMap_map]
  rfl

private theorem starRefinement_aux_physical (h : T.labelling n) {b : StarRefinement.Bag}
    (hb : b ∈ T.bags) (i : Fin b.edges) (hi : b.label i < n) :
    starRefinement_aux_neg O T b i = false := by
  have neg : ¬ starRefinement_aux_sign O T.links [b.id] (b.label i) := by
    rintro ⟨l,hl,hk,_⟩
    exact hi.not_ge (h.2.2.2.1 l hl _ hk)
  simp [starRefinement_aux_neg,(h.1 b hb).2 i hi,neg]

private theorem starRefinement_aux_labelled (O : SignedTree) (ht : T.topology) (h : T.labelling n) :
    (starRefinement_aux_out O T).Labelled n := by
  unfold SignedSumTrees.SignedTree.Labelled
  simp only [starRefinement_aux_out,List.map_map,
    show Bag.id ∘ starRefinement_aux_materialize O T = StarRefinement.Bag.id from rfl,
    show Link.id ∘ starRefinement_aux_back = StarRefinement.Link.id from rfl,
    starRefinement_aux_backKeys]
  refine ⟨ht.1,ht.2.1,ht.2.2.1,?_,?_,?_,?_,h.2.2.1,?_,?_⟩
  · intro a ha b hb
    exact (starRefinement_aux_backPath _ _ _).mpr (ht.2.2.2.2 a ha b hb)
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hl₁,hl₂,hn⟩ := ht.2.2.2.1 l hl
    exact ⟨hl₁,hl₂,fun hp ↦ hn ((starRefinement_aux_backDrop _ _ _ _).mp hp)⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨(h.1 _ hb).1,starRefinement_aux_physical h hb⟩
  · intro i
    obtain ⟨b,hb,hb'⟩ := h.2.1 i
    refine ⟨starRefinement_aux_materialize O T b,⟨List.mem_map_of_mem hb.1,hb.2⟩,?_⟩
    rintro c ⟨hc,ha⟩
    obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hc
    exact congrArg _ (hb' a ⟨hm,ha⟩)
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact h.2.2.2.1 l hl
  · intro c hc i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    refine (h.2.2.2.2 b hb i hi).trans ⟨?_,?_⟩
    · rintro ⟨l,hl,hb',hk⟩
      exact ⟨_,List.mem_map_of_mem hl,hb'.imp Eq.symm Eq.symm,hk⟩
    · rintro ⟨j,hj,hb',hk⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
      exact ⟨_,hl,hb'.imp Eq.symm Eq.symm,hk⟩

end StarOutput

section StarShores

open private GroupOptimization.StarRefinement.without joined_rev joined_cat joined_link reach_deleted_end side_cases same_far below_iff
  from GroupOptimization.TU.StarRefinement

open private port_size port_mem from GroupOptimization.TU.LaminarTreeAlg

variable {n : ℕ} {T : StarRefinement.SumTree} {l k : StarRefinement.Link} {a r x : ℕ}

private theorem starRefinement_aux_away (ht : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links)
    (hne : k ≠ l) (ha : k.incident a) (hx : x ∈ T.bags.map StarRefinement.Bag.id)
    (hn : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links k) a x) (hb : l.incident a) :
    StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) a x := by
  have kne : k.id ≠ l.id := fun h ↦ hne (List.inj_on_of_nodup_map ht.2.2.1 hk hl h)
  have hm : k ∈ GroupOptimization.StarRefinement.without T.links l := List.mem_filter.mpr ⟨hk,by simpa using kne⟩
  have he : l ∈ GroupOptimization.StarRefinement.without T.links k := List.mem_filter.mpr ⟨hl,by simpa using Ne.symm kne⟩
  have aux (y) (hy : l.incident y) (p : StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) y x) :
      StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) a x := by
    have q : StarRefinement.joined (GroupOptimization.StarRefinement.without T.links k) a y := by
      rcases hb with rfl|rfl <;> rcases hy with rfl|rfl
      · exact .refl _
      · exact joined_link he
      · exact joined_rev (joined_link he)
      · exact .refl _
    have h := reach_deleted_end ht hk (fun _ h ↦ (List.mem_filter.mp h).1) (joined_rev p)
      (fun g ↦ hn (joined_cat q (joined_rev g)))
    rcases ha with rfl|rfl
    · exact joined_rev h
    · exact joined_rev (joined_cat h (joined_link hm))
  rcases side_cases ht hl hx with h|h
  · exact aux l.left (.inl rfl) h
  · exact aux l.right (.inr rfl) h

private def starRefinement_aux_subtree (T : StarRefinement.SumTree) (r : ℕ) (l : StarRefinement.Link) :=
  (T.bags.map StarRefinement.Bag.id).toFinset.filter fun i ↦
    ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r i

private theorem starRefinement_aux_inside (ht : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links)
    (hne : k ≠ l) (ha : k.incident a) (hb : l.incident a)
    (hn : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r a)
    (hx : x ∈ T.bags.map StarRefinement.Bag.id)
    (h : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links k) a x) :
    ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r x :=
  fun p ↦ hn (joined_cat p (joined_rev (starRefinement_aux_away ht hl hk hne ha hx h hb)))

private theorem starRefinement_aux_shrinks (ht : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links)
    (hne : k ≠ l) (ha : k.incident a) (hb : l.incident a)
    (hn : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r a)
    (hm : a ∈ T.bags.map StarRefinement.Bag.id) :
    (starRefinement_aux_subtree T a k).card < (starRefinement_aux_subtree T r l).card := by
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def,starRefinement_aux_subtree,Finset.subset_iff,Finset.mem_filter,List.mem_toFinset]
  refine ⟨fun x h ↦ ⟨h.1,starRefinement_aux_inside ht hl hk hne ha hb hn h.1 h.2⟩,?_⟩
  exact fun h ↦ (h ⟨hm,hn⟩).2 (.refl _)

private def starRefinement_aux_children (T : StarRefinement.SumTree) (b : StarRefinement.Bag)
    (l : StarRefinement.Link) :=
  T.links.toFinset.filter fun k ↦ k ≠ l ∧ k.incident b.id

private theorem starRefinement_aux_child {b : StarRefinement.Bag} :
    k ∈ starRefinement_aux_children T b l ↔ k ∈ T.links ∧ k ≠ l ∧ k.incident b.id := by
  simp [starRefinement_aux_children]

private def starRefinement_aux_real (n : ℕ) (b : StarRefinement.Bag) :=
  Finset.univ.filter fun i : Fin n ↦ i.val ∈ b.labels

private theorem starRefinement_aux_slots {b : StarRefinement.Bag} (ht : T.labelling n)
    (hb : b ∈ T.bags) (l : StarRefinement.Link) :
    b.edges ≤ (starRefinement_aux_real n b).card + l.keys.length +
      ∑ k ∈ starRefinement_aux_children T b l, k.keys.length := by
  let X := (starRefinement_aux_real n b).image Fin.val
  let Y := (starRefinement_aux_children T b l).biUnion fun k ↦ k.keys.toFinset
  have h : Finset.univ.image b.label ⊆ X ∪ l.keys.toFinset ∪ Y := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    by_cases hi : b.label i < n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨_,hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,rfl⟩,rfl⟩))
    obtain ⟨k,hk,he,ha⟩ := (ht.2.2.2.2 b hb _ (le_of_not_gt hi)).mp ⟨i,rfl⟩
    by_cases eq : k = l
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (eq ▸ ha)))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,starRefinement_aux_child.mpr ⟨hk,eq,he⟩,List.mem_toFinset.mpr ha⟩)
  have le := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ (ht.1 b hb).1,Finset.card_univ,Fintype.card_fin] at le
  exact le.trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)))
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ List.toFinset_card_le _)))

private theorem starRefinement_aux_otherEnd (ht : T.topology) (hl : l ∈ T.links)
    (ha : l.incident a) : ∃ b ∈ T.bags, l.incident b.id ∧
      ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) a b.id := by
  obtain ⟨he,hf,hn⟩ := ht.2.2.2.1 l hl
  rcases ha with rfl|rfl
  · obtain ⟨b,hb,e⟩ := List.mem_map.mp hf
    exact ⟨b,hb,.inr e,by rwa [e]⟩
  · obtain ⟨b,hb,e⟩ := List.mem_map.mp he
    exact ⟨b,hb,.inl e,by rw [e]; exact fun h ↦ hn (joined_rev h)⟩

private theorem starRefinement_aux_branch {b : StarRefinement.Bag} (ht : T.proper n)
    (hb : b ∈ T.bags) (hl : l ∈ T.links) (ha : l.incident b.id)
    (hr : r ∈ T.bags.map StarRefinement.Bag.id)
    (hn : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r b.id) :
    (starRefinement_aux_real n b).card +
      ∑ k ∈ starRefinement_aux_children T b l, (T.below b.id k n).toFinset.card ≤
      (T.below r l n).toFinset.card := by
  let real := starRefinement_aux_real n b
  let kids := starRefinement_aux_children T b l
  let blocks := fun k ↦ (T.below b.id k n).toFinset
  have idb := List.mem_map_of_mem (f := StarRefinement.Bag.id) hb
  have dis : (kids : Set _).PairwiseDisjoint blocks := by
    intro k hk j hj ne
    obtain ⟨hk,_,ki⟩ := starRefinement_aux_child.mp hk
    obtain ⟨hj,_,ji⟩ := starRefinement_aux_child.mp hj
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨c,⟨hc,hic⟩,_⟩ := ht.2.1.2.1 i
    exact (below_iff ht.1 ht.2.1 idb hj hc hic).mp (Set.mem_toFinset.mp hi')
      (starRefinement_aux_away ht.1 hj hk ne ki (List.mem_map_of_mem hc)
        ((below_iff ht.1 ht.2.1 idb hk hc hic).mp (Set.mem_toFinset.mp hi)) ji)
  have dis' : Disjoint real (kids.biUnion blocks) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hi'
    have hic := (Finset.mem_filter.mp hi).2
    exact (below_iff ht.1 ht.2.1 idb (starRefinement_aux_child.mp hk).1 hb hic).mp
      (Set.mem_toFinset.mp hik) (.refl _)
  have sub : real ∪ kids.biUnion blocks ⊆ (T.below r l n).toFinset := by
    intro i hi
    apply Set.mem_toFinset.mpr
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (below_iff ht.1 ht.2.1 hr hl hb (Finset.mem_filter.mp hi).2).mpr hn
    obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hk,he,hk'⟩ := starRefinement_aux_child.mp hk
    obtain ⟨c,⟨hc,hic⟩,_⟩ := ht.2.1.2.1 i
    exact (below_iff ht.1 ht.2.1 hr hl hc hic).mpr
      (starRefinement_aux_inside ht.1 hl hk he hk' ha hn (List.mem_map_of_mem hc)
        ((below_iff ht.1 ht.2.1 idb hk hc hic).mp (Set.mem_toFinset.mp hik)))
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis',Finset.card_biUnion dis] at bound
  exact bound

private theorem starRefinement_aux_belowSize {r : ℕ} {l : StarRefinement.Link} (ht : T.proper n) (hl : l ∈ T.links)
    (hr : l.incident r) :
    l.keys.length + 1 ≤ (T.below r l n).toFinset.card := by
  obtain ⟨b,hb,ha,hn⟩ := starRefinement_aux_otherEnd ht.1 hl hr
  have rid : r ∈ T.bags.map StarRefinement.Bag.id :=
    hr.elim (fun he ↦ he.symm ▸ (ht.1.2.2.2.1 l hl).1) (fun he ↦ he.symm ▸ (ht.1.2.2.2.1 l hl).2.1)
  have size := (port_size ht hb (port_mem.mpr ⟨hl,ha⟩)).1
  have slots := starRefinement_aux_slots ht.2.1 hb l
  have le := starRefinement_aux_branch ht hb hl ha rid hn
  have recBound : ∑ k ∈ starRefinement_aux_children T b l, k.keys.length ≤
      ∑ k ∈ starRefinement_aux_children T b l, (T.below b.id k n).toFinset.card := by
    refine Finset.sum_le_sum ?_
    intro k hk
    obtain ⟨h,he,hk'⟩ := starRefinement_aux_child.mp hk
    have small := starRefinement_aux_shrinks ht.1 hl h he hk' ha hn (List.mem_map_of_mem hb)
    exact Nat.le_of_succ_le (starRefinement_aux_belowSize ht h hk')
  omega
termination_by (starRefinement_aux_subtree T r l).card
decreasing_by exact small

private theorem starRefinement_aux_shore (O : SignedTree) (ht : T.proper n) (hl : l ∈ T.links)
    (hr : l.incident r) (ha : l.incident a)
    (hne : ¬ StarRefinement.joined (GroupOptimization.StarRefinement.without T.links l) r a) :
    l.keys.length + 1 ≤ (starRefinement_aux_out O T).shoreSize n (starRefinement_aux_back l) a := by
  have ids (z) (hz : l.incident z) : z ∈ T.bags.map StarRefinement.Bag.id :=
    hz.elim (fun he ↦ he.symm ▸ (ht.1.2.2.2.1 l hl).1) (fun he ↦ he.symm ▸ (ht.1.2.2.2.1 l hl).2.1)
  have h := starRefinement_aux_belowSize ht hl hr
  rw [← Set.ncard_eq_toFinset_card'] at h
  apply h.trans
  unfold SignedSumTrees.SignedTree.shoreSize
  refine Set.ncard_le_ncard (s := T.below r l n)
    (t := {i : Fin n | ∃ b ∈ (starRefinement_aux_out O T).bags, i.val ∈ b.labels ∧
      joined ((starRefinement_aux_out O T).links.filter fun j ↦ j.id != l.id) a b.id}) ?_
  intro i hi
  obtain ⟨b,⟨hb,hib⟩,_⟩ := ht.2.1.2.1 i
  have hn := (below_iff ht.1 ht.2.1 (ids _ hr) hl hb hib).mp hi
  have path := same_far ht.1 hl (ids _ hr) (ids _ ha) (List.mem_map_of_mem hb) hne hn
  exact ⟨starRefinement_aux_materialize O T b,List.mem_map_of_mem hb,hib,
    (starRefinement_aux_backDrop T.links l.id _ _).mpr path⟩

private theorem starRefinement_aux_shores (O : SignedTree) (ht : T.proper n) :
    ∀ k ∈ (starRefinement_aux_out O T).links,
      k.keys.length + 1 ≤ (starRefinement_aux_out O T).shoreSize n k k.left ∧
      k.keys.length + 1 ≤ (starRefinement_aux_out O T).shoreSize n k k.right := by
  intro k hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  have hn := (ht.1.2.2.2.1 l hl).2.2
  exact ⟨starRefinement_aux_shore O ht hl (.inr rfl) (.inl rfl) (fun h ↦ hn (joined_rev h)),
    starRefinement_aux_shore O ht hl (.inl rfl) (.inr rfl) hn⟩

end StarShores

section StarKernel

private def starRefinement_aux_ring (R : Type) [CommRing R] : Prop :=
  Function.Surjective (Int.castRingHom R) ∧
    ∀ {m e : ℕ} (A : Matrix (Fin m) (Fin e) ℤ), TU A →
      ∀ z, A.map (Int.castRingHom R) *ᵥ z = 0 ↔
        ∃ x : Fin e → ℤ, A *ᵥ x = 0 ∧ ∀ i, (x i : R) = z i

private theorem starRefinement_aux_intRing : starRefinement_aux_ring ℤ := by
  refine ⟨fun a ↦ ⟨a,by simp⟩,?_⟩
  intro m e A _ z
  have eq : A.map (Int.castRingHom ℤ) = A := by ext; simp
  rw [eq]
  simp only [Int.cast_id,← funext_iff,exists_eq_right]

private theorem starRefinement_aux_bitRing : starRefinement_aux_ring (ZMod 2) := by
  refine ⟨fun a ↦ ⟨a.val,by simp⟩,?_⟩
  intro m e A h z
  let u := LaminarTrees.normalize A h
  have lift := LaminarTrees.table_lift u.block (z ∘ u.order)
  have ker (x : Fin e → ℤ) : BinaryMatroids.tableau u.block *ᵥ (x ∘ u.order) = 0 ↔
      A *ᵥ x = 0 := by simpa using u.kernel x
  rw [← u.kernel z,← lift]
  constructor
  · rintro ⟨x,hx,hz⟩
    refine ⟨x ∘ u.order.symm,(ker _).mp ?_,fun i ↦ ?_⟩
    · simpa [Function.comp_def] using hx
    · simpa using hz (u.order.symm i)
  · rintro ⟨x,hx,hz⟩
    exact ⟨x ∘ u.order,(ker x).mpr hx,fun i ↦ hz _⟩

variable {R : Type} [CommRing R] {O : SignedTree} {T : StarRefinement.SumTree}
  {b : StarRefinement.Bag} {n : ℕ}

private theorem starRefinement_aux_tensions {v m e : ℕ} {G : Polyhedra.Digraph v e}
    {A : Matrix (Fin m) (Fin e) ℤ} (ring : starRefinement_aux_ring R)
    (ht : TU A) (h : LaminarTrees.Tensions A G) (z : Fin e → R) :
    A.map (Int.castRingHom R) *ᵥ z = 0 ↔
      ∃ p : Fin v → R, ∀ j, z j = p (G.head j) - p (G.tail j) := by
  rw [ring.2 A ht]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨p,hp⟩ := (h x).mp hx
    exact ⟨fun i ↦ (p i : R),fun i ↦ by rw [← hz,hp,Int.cast_sub]⟩
  · rintro ⟨p,hp⟩
    choose q hq using fun i ↦ ring.1 (p i)
    refine ⟨fun i ↦ q (G.head i) - q (G.tail i),(h _).mpr ⟨q,fun _ ↦ rfl⟩,fun i ↦ ?_⟩
    rw [Int.cast_sub,hp]
    exact congrArg₂ (· - ·) (hq _) (hq _)

private def starRefinement_aux_equation {e : ℕ} (d : StarRefinement.Display e) (z : Fin e → R) : Prop :=
  match d with
  | .graphic _ G => G.incidence.map (Int.castRingHom R) *ᵥ z = 0
  | .cographic v G => ∃ p : Fin v → R, ∀ j, z j = p (G.head j) - p (G.tail j)
  | .matrix _ A => ∃ x, A *ᵥ x = 0 ∧ ∀ j, (x j : R) = z j

private theorem starRefinement_aux_allows_eq (b : StarRefinement.Bag) (x : ℕ → R) :
    b.allows x ↔ starRefinement_aux_equation b.rep
      (fun j ↦ StarRefinement.signed (b.neg j) (x (b.label j))) := by
  unfold StarRefinement.Bag.allows
  dsimp only
  cases b.rep <;> rfl

private theorem starRefinement_aux_block_eq {e v : ℕ} (G : Polyhedra.Digraph v e) :
    LaminarTrees.Tensions (LaminarTrees.tensionBlock G).matrix G := by
  obtain ⟨N,⟨hE,hn⟩,_⟩ := BinaryMatroids.exists_column_matroid (overQ G.incidence) Set.univ
  exact (LaminarTrees.tension_spec G (M := N.dual)
    (by rw [Matroid.dual_dual]; exact ⟨hE,hn⟩)).2.2

private theorem starRefinement_aux_blocks (ho : O.Valid n false)
    (old : ∀ r A, b.rep = .matrix r A → starRefinement_aux_keep O b) :
    TU (starRefinement_aux_dataOf O b).A ∧
    ∀ (K : Type) [CommRing K], starRefinement_aux_ring K → ∀ z : Fin b.edges → K,
      (starRefinement_aux_dataOf O b).A.map (Int.castRingHom K) *ᵥ z = 0 ↔
        starRefinement_aux_equation b.rep z := by
  by_cases h : starRefinement_aux_keep O b
  · obtain ⟨a,ha,rfl⟩ := h
    rw [starRefinement_aux_data_init ho.1 ha]
    obtain ⟨tu,M,_,kind,_⟩ := ho.2.2 _ ha
    refine ⟨tu,?_⟩
    intro K f ring z
    unfold BagKind at kind
    cases he : a.kind with
    | cographic v G =>
      rw [he] at kind
      simp only [starRefinement_aux_bag,he,starRefinement_aux_equation]
      exact starRefinement_aux_tensions ring tu kind.1.2.2 z
    | graphic | sporadic =>
      simp only [starRefinement_aux_bag,he,starRefinement_aux_equation]
      exact ring.2 a.A tu z
  · rw [starRefinement_aux_dataOf,dite_eq_right h]
    cases e : b.rep with
    | matrix r A => exact (h (old r A e)).elim
    | graphic v G => exact ⟨Polyhedra.incidence_tu G,fun _ _ _ _ ↦ Iff.rfl⟩
    | cographic v G => exact ⟨starRefinement_aux_tuBlock G,fun _ _ ring ↦
        starRefinement_aux_tensions ring (starRefinement_aux_tuBlock G) (starRefinement_aux_block_eq G)⟩

private def starRefinement_aux_flip (s : ℕ → Prop) (x : ℕ → R) (a : ℕ) :=
  StarRefinement.signed (decide (s a)) (x a)

private theorem starRefinement_aux_involution (s : ℕ → Prop) (x : ℕ → R) :
    starRefinement_aux_flip s (starRefinement_aux_flip s x) = x := by
  funext a
  by_cases h : s a <;> simp [starRefinement_aux_flip,StarRefinement.signed,h]

private theorem starRefinement_aux_agrees (ho : O.Valid n false)
    (ring : starRefinement_aux_ring R)
    (old : ∀ r A, b.rep = .matrix r A → starRefinement_aux_keep O b)
    {s : ℕ → Prop} (eq : ∀ i, starRefinement_aux_sign O T.links [b.id] (b.label i) ↔ s (b.label i))
    (x : ℕ → R) :
    (starRefinement_aux_materialize O T b).Allows x ↔ b.allows (starRefinement_aux_flip s x) := by
  rw [starRefinement_aux_allows_eq,← (starRefinement_aux_blocks ho old).2 R ring]
  apply iff_of_eq
  unfold Bag.Allows starRefinement_aux_materialize
  dsimp only
  congr 2
  funext i
  unfold starRefinement_aux_neg starRefinement_aux_flip StarRefinement.signed
  change StarRefinement.signed (b.neg i ^^ decide (starRefinement_aux_sign O T.links [b.id] (b.label i)))
    (x (b.label i)) = StarRefinement.signed (b.neg i)
      (StarRefinement.signed (decide (s (b.label i))) (x (b.label i)))
  by_cases h : s (b.label i) <;> cases e : b.neg i <;> simp [StarRefinement.signed,eq,h]

private def starRefinement_aux_known (O : SignedTree) (T : StarRefinement.SumTree) :=
  ∀ b ∈ T.bags, ∀ r A, b.rep = .matrix r A → starRefinement_aux_keep O b

private theorem starRefinement_aux_trace (ho : O.Valid n false)
    (ring : starRefinement_aux_ring R) (ht : T.labelling n)
    (old : starRefinement_aux_known O T) {bs : List StarRefinement.Bag}
    (hm : ∀ b ∈ bs, b ∈ T.bags)
    (only : starRefinement_aux_oneEnd O T.links (bs.map StarRefinement.Bag.id))
    (D : Set ℕ) (x : ℕ → R) :
    traceOn (bs.map (starRefinement_aux_materialize O T)) D x ↔ StarRefinement.patchTrace bs D
      (starRefinement_aux_flip (starRefinement_aux_sign O T.links (bs.map StarRefinement.Bag.id)) x) := by
  let s := starRefinement_aux_sign O T.links (bs.map StarRefinement.Bag.id)
  have eq (b) (hb : b ∈ bs) (y : ℕ → R) :
      (starRefinement_aux_materialize O T b).Allows y ↔ b.allows (starRefinement_aux_flip s y) :=
    starRefinement_aux_agrees ho ring (old _ (hm _ hb))
      (starRefinement_aux_sameSide ht (hm _ hb) (List.mem_map_of_mem hb) only) y
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨starRefinement_aux_flip s y,?_,fun b hb ↦ (eq b hb y).mp (h _ (List.mem_map_of_mem hb))⟩
    intro i hi
    exact congrArg (StarRefinement.signed (decide (s i))) (hy hi)
  · rintro ⟨y,hy,h⟩
    refine ⟨starRefinement_aux_flip s y,?_,?_⟩
    · intro i hi
      exact (congrArg (StarRefinement.signed (decide (s i))) (hy hi)).trans
        (congrFun (starRefinement_aux_involution s x) i)
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [eq b hb,starRefinement_aux_involution]
      exact h _ hb

end StarKernel

section StarPatch

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ}
  {as bs kept : List StarRefinement.Bag} {rem add ls ks : List StarRefinement.Link}

private theorem starRefinement_aux_notKept (ht : T.topology)
    (hp : T.bags.Perm (as ++ kept)) {i : ℕ} (hi : i ∈ kept.map StarRefinement.Bag.id) :
    i ∉ as.map StarRefinement.Bag.id := by
  have nd := (hp.map StarRefinement.Bag.id).nodup_iff.mp ht.2.1
  rw [List.map_append] at nd
  exact fun h ↦ (List.nodup_append'.mp nd).2.2 h hi

private def starRefinement_aux_routeEnd (as bs : List StarRefinement.Bag) (i j : ℕ) : Prop :=
  if i ∈ as.map StarRefinement.Bag.id then j ∈ bs.map StarRefinement.Bag.id else j = i

private theorem starRefinement_aux_moveEnd (ht : T.topology) (hu : U.topology)
    (hp : T.bags.Perm (as ++ kept)) (hq : U.bags.Perm (bs ++ kept))
    {i j : ℕ} (hi : i ∈ T.bags.map StarRefinement.Bag.id)
    (he : starRefinement_aux_routeEnd as bs i j) :
    (i ∈ as.map StarRefinement.Bag.id ↔ j ∈ bs.map StarRefinement.Bag.id) ∧
      ∀ b ∈ kept, (i = b.id ↔ j = b.id) := by
  unfold starRefinement_aux_routeEnd at he
  by_cases h : i ∈ as.map StarRefinement.Bag.id
  · rw [ite_eq_left h] at he
    refine ⟨iff_of_true h he,fun b hb ↦ iff_of_false ?_ ?_⟩
    · rintro rfl
      exact starRefinement_aux_notKept ht hp (List.mem_map_of_mem hb) h
    · rintro rfl
      exact starRefinement_aux_notKept hu hq (List.mem_map_of_mem hb) he
  · rw [ite_eq_right h] at he
    subst j
    have mem := (hp.map StarRefinement.Bag.id).mem_iff.mp hi
    rw [List.map_append] at mem
    exact ⟨iff_of_false h (starRefinement_aux_notKept hu hq ((List.mem_append.mp mem).resolve_left h)),
      fun _ _ ↦ Iff.rfl⟩

private def starRefinement_aux_fresh (O : SignedTree) (ls : List StarRefinement.Link) :=
  ∀ l ∈ ls, l.id ∉ O.links.map Link.id

private theorem starRefinement_aux_signMap (O : SignedTree)
    (ht : T.links.Perm (rem ++ ls)) (hu : U.links.Perm (add ++ ks))
    (hr : starRefinement_aux_fresh O rem) (ha : starRefinement_aux_fresh O add)
    (matchup : List.Forall₂ (StarRefinement.reroutes as bs) ls ks)
    {ids jds : List ℕ}
    (eq : ∀ l ∈ ls, ∀ k ∈ ks, StarRefinement.reroutes as bs l k →
      (l.left ∈ ids ↔ k.left ∈ jds) ∧ (l.right ∈ ids ↔ k.right ∈ jds)) :
    starRefinement_aux_sign O T.links ids = starRefinement_aux_sign O U.links jds := by
  obtain ⟨left,right⟩ := starRefinement_aux_mates matchup
  funext i
  apply propext
  constructor
  · rintro ⟨l,hl,hk,a,hb,hid,h⟩
    have hls := (List.mem_append.mp (ht.mem_iff.mp hl)).resolve_left
      (fun hm ↦ hr l hm (List.mem_map.mpr ⟨_,hb,hid⟩))
    obtain ⟨k,hks,r⟩ := left l hls
    obtain ⟨el,er⟩ := eq _ hls _ hks r
    exact ⟨k,hu.mem_iff.mpr (List.mem_append_right _ hks),by rwa [r.2.1],a,hb,hid.trans r.1.symm,
      by rwa [← el,← er]⟩
  · rintro ⟨k,hk,hl,a,hb,hid,h⟩
    have hks := (List.mem_append.mp (hu.mem_iff.mp hk)).resolve_left
      (fun hm ↦ ha k hm (List.mem_map.mpr ⟨_,hb,hid⟩))
    obtain ⟨l,hls,r⟩ := right k hks
    obtain ⟨el,er⟩ := eq _ hls _ hks r
    exact ⟨l,ht.mem_iff.mpr (List.mem_append_right _ hls),by rwa [← r.2.1],a,hb,hid.trans r.1,
      by rwa [el,er]⟩

private theorem starRefinement_aux_exposed (O : SignedTree) (T : StarRefinement.SumTree)
    (as : List StarRefinement.Bag) (rem : List StarRefinement.Link) :
    exposed (as.map (starRefinement_aux_materialize O T)) (rem.map starRefinement_aux_back) =
      StarRefinement.patchLabels as \ StarRefinement.linkLabels rem := by
  ext i
  simp only [exposed,StarRefinement.patchLabels,StarRefinement.linkLabels,Set.mem_sdiff,
    Set.mem_ofPred_eq,List.mem_map,exists_exists_and_eq_and]
  rfl

private theorem starRefinement_aux_mapRoute
    (ft : StarRefinement.Bag → Bag) (fu : StarRefinement.Bag → Bag)
    (it : ∀ b, (ft b).id = b.id) (iu : ∀ b, (fu b).id = b.id)
    (h : List.Forall₂ (StarRefinement.reroutes as bs) ls ks) :
    let reroute := fun i j ↦ if i ∈ (as.map ft).map Bag.id then j ∈ (bs.map fu).map Bag.id else i = j
    List.Forall₂ (fun l k ↦ l.id = k.id ∧ l.keys = k.keys ∧
      reroute l.left k.left ∧ reroute l.right k.right) (ls.map starRefinement_aux_back)
        (ks.map starRefinement_aux_back) := by
  have e : Bag.id ∘ ft = StarRefinement.Bag.id := funext it
  have f : Bag.id ∘ fu = StarRefinement.Bag.id := funext iu
  simp only [List.map_map,e,f]
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    obtain ⟨he,hk,hl,hr⟩ := p
    exact .cons ⟨he.symm,hk.symm,by simpa only [starRefinement_aux_back,eq_comm] using! hl,
      by simpa only [starRefinement_aux_back,eq_comm] using! hr⟩ ih

private theorem starRefinement_aux_patchLift
    (ho : O.Valid n false) (ht : T.topology) (lab : T.labelling n)
    (kt : starRefinement_aux_known O T) (ku : starRefinement_aux_known O U)
    (hr : starRefinement_aux_fresh O rem) (ha : starRefinement_aux_fresh O add)
    (only : starRefinement_aux_oneEnd O T.links (as.map StarRefinement.Bag.id))
    (h : StarRefinement.Patch n T U as bs rem add) :
    Replacement n (starRefinement_aux_out O T) (starRefinement_aux_out O U)
      (as.map (starRefinement_aux_materialize O T)) (bs.map (starRefinement_aux_materialize O U))
      (rem.map starRefinement_aux_back) (add.map starRefinement_aux_back) := by
  obtain ⟨hu,labels,⟨keep,hp,hq⟩,⟨xs,ys,hx,hy,heads⟩,bd,hz,hf⟩ := h
  have src (b) (hb : b ∈ as) := hp.mem_iff.mpr (List.mem_append_left _ hb)
  have dst (b) (hb : b ∈ bs) := hq.mem_iff.mpr (List.mem_append_left _ hb)
  have moves (l) (hl : l ∈ xs) (k) (e : StarRefinement.reroutes as bs l k) :=
    let ends := ht.2.2.2.1 l (hx.mem_iff.mpr (List.mem_append_right _ hl))
    And.intro (starRefinement_aux_moveEnd ht hu hp hq ends.1 e.2.2.1)
      (starRefinement_aux_moveEnd ht hu hp hq ends.2.1 e.2.2.2)
  have ids := starRefinement_aux_signMap O hx hy hr ha heads
    (ids := as.map StarRefinement.Bag.id) (jds := bs.map StarRefinement.Bag.id)
    (fun l hl k _ e ↦ ⟨(moves l hl k e).1.1,(moves l hl k e).2.1⟩)
  have other : starRefinement_aux_oneEnd O U.links (bs.map StarRefinement.Bag.id) := by
    rintro k hk old ⟨hl,hr⟩
    have hky := (List.mem_append.mp (hy.mem_iff.mp hk)).resolve_left (fun he ↦ ha k he old)
    obtain ⟨l,hlx,e⟩ := (starRefinement_aux_mates heads).2 k hky
    obtain ⟨left,right⟩ := moves l hlx k e
    exact only l (hx.mem_iff.mpr (List.mem_append_right _ hlx)) (e.1 ▸ old)
      ⟨left.1.mpr hl,right.1.mpr hr⟩
  have same : keep.map (starRefinement_aux_materialize O T) =
      keep.map (starRefinement_aux_materialize O U) := by
    apply List.map_congr_left
    intro b hb
    have signs := starRefinement_aux_signMap O hx hy hr ha heads
      (ids := [b.id]) (jds := [b.id]) (fun l hl k _ e ↦ by
        simp only [List.mem_singleton]
        exact ⟨(moves l hl k e).1.2 b hb,(moves l hl k e).2.2 b hb⟩)
    have neg : starRefinement_aux_neg O T b = starRefinement_aux_neg O U b := by
      funext i
      simp only [starRefinement_aux_neg,signs]
    simp only [starRefinement_aux_materialize,neg]
  have trace (R : Type) [CommRing R] (ring : starRefinement_aux_ring R)
      (h : ∀ x : ℕ → R, StarRefinement.patchTrace as
        (StarRefinement.patchLabels as \ StarRefinement.linkLabels rem) x ↔
        StarRefinement.patchTrace bs (StarRefinement.patchLabels as \ StarRefinement.linkLabels rem) x)
      (x : ℕ → R) :
      traceOn (as.map (starRefinement_aux_materialize O T))
        (StarRefinement.patchLabels as \ StarRefinement.linkLabels rem) x ↔
      traceOn (bs.map (starRefinement_aux_materialize O U))
        (StarRefinement.patchLabels as \ StarRefinement.linkLabels rem) x := by
    rw [starRefinement_aux_trace ho ring lab kt src only,
      starRefinement_aux_trace ho ring labels ku dst other,ids,h]
  refine ⟨starRefinement_aux_labelled O hu labels,?_,?_,?_,?_,?_,?_⟩
  · intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (starRefinement_aux_blocks ho (ku b (dst b hb))).1
  · refine ⟨keep.map (starRefinement_aux_materialize O U),?_,?_⟩
    · rw [← same,← List.map_append]
      exact hp.map _
    · rw [← List.map_append]
      exact hq.map _
  · refine ⟨xs.map starRefinement_aux_back,ys.map starRefinement_aux_back,?_,?_,
      starRefinement_aux_mapRoute _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) heads⟩
    · rw [← List.map_append]
      exact hx.map _
    · rw [← List.map_append]
      exact hy.map _
  · rw [starRefinement_aux_exposed,starRefinement_aux_exposed,bd]
  · rw [starRefinement_aux_exposed]
    exact trace ℤ starRefinement_aux_intRing hz
  · rw [starRefinement_aux_exposed]
    exact trace (ZMod 2) starRefinement_aux_bitRing hf

end StarPatch

section StarValid

open Set
open private label_preimage_size from GroupOptimization.TU.StarRefinement
open private port_size port_mem new_marked from GroupOptimization.TU.LaminarTreeAlg

variable {O : SignedTree} {T : StarRefinement.SumTree}
  {n v m : ℕ} {b : StarRefinement.Bag} {M : Matroid (Fin b.edges)}

private theorem starRefinement_aux_realEnd (O : SignedTree) (ground : M.E = Set.univ)
    (ht : T.labelling n) (hb : b ∈ T.bags) {l : StarRefinement.Link} (hl : l ∈ T.links)
    (hi : l.incident b.id) (h : StarRefinement.ProperEnd b M l) :
    ProperAt (starRefinement_aux_materialize O T b) M (starRefinement_aux_back l) := by
  have size := label_preimage_size ht hb hl hi
  change SeparatorEnd M (b.label ⁻¹' l.labels) ∧ 2 * l.keys.length + 1 ≤ b.edges
  unfold StarRefinement.ProperEnd at h
  dsimp only at h
  generalize l.keys.length = k at h size ⊢
  split at h
  · exact ⟨Or.inl ((Set.ncard_eq_zero (Set.toFinite _)).mp size),h⟩
  · obtain ⟨f,hf⟩ := Set.ncard_eq_one.mp size
    exact ⟨Or.inr (Or.inl ⟨f,hf,by rw [ground]; trivial,h.2 f (hf.symm ▸ mem_singleton _)⟩),h.1⟩
  · exact ⟨Or.inr (Or.inr ⟨size,h.2⟩),h.1⟩
  · contradiction

private theorem starRefinement_aux_arcs {G : Polyhedra.Digraph v m}
    (h : Polyhedra.Digraph.Connected G) (hv : Nonempty (Fin v)) (hl : StarRefinement.Loopless G) :
    ArcEndpoints.Connected G := by
  let _ : Nonempty (Fin v) := hv
  refine ⟨?_⟩
  intro u w
  have path := h u w
  induction path with
  | rel x y e =>
    obtain ⟨i,_,rfl,rfl⟩ := e
    exact SimpleGraph.Adj.reachable ⟨hl i,.inl ⟨i,rfl,rfl⟩⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem starRefinement_aux_coherent {G : Polyhedra.Digraph v m} {D : Set (Fin m)}
    (h : StarRefinement.CoherentStar G D) : DirectedStar G D := by
  obtain ⟨hd,c,he,h⟩ := h
  refine ⟨hd,c,he,?_⟩
  rcases h with h|h
  · exact .inl fun i hi ↦ (h.1 i hi).1
  · exact .inr fun i hi ↦ (h.1 i hi).1

private theorem starRefinement_aux_indicator {G : Polyhedra.Digraph v m} {D : Set (Fin m)}
    (h : StarRefinement.CoherentStar G D) :
    ∃ p : Fin v → ℤ, ∀ i, D.indicator (fun _ ↦ (1 : ℤ)) i = p (G.head i) - p (G.tail i) := by
  obtain ⟨_,c,he,h⟩ := h
  rcases h with h|h
  · refine ⟨fun v ↦ if v = c then -1 else 0,fun i ↦ ?_⟩
    by_cases hi : i ∈ D
    · simp [hi,(h.1 i hi).1,(h.1 i hi).2]
    · rw [indicator_of_notMem hi]
      simp [he] at hi
      simp [hi.1,hi.2]
  · refine ⟨fun v ↦ if v = c then 1 else 0,fun i ↦ ?_⟩
    by_cases hi : i ∈ D
    · simp [hi,(h.1 i hi).1,(h.1 i hi).2]
    · rw [indicator_of_notMem hi]
      simp [he] at hi
      simp [hi.1,hi.2]

private def starRefinement_aux_goodBag (O : SignedTree) (T : StarRefinement.SumTree)
    (b : StarRefinement.Bag) : Prop :=
  let a := starRefinement_aux_materialize O T b
  TU a.A ∧ ∃ N, ColumnMatroid a.A N ∧ BagKind (starRefinement_aux_out O T) a N true ∧
    ∀ k ∈ (starRefinement_aux_out O T).links, k.atBag a → ProperAt a N k

private theorem starRefinement_aux_stars (ht : StarRefinement.StarOutput (starRefinement_aux_tree O) T)
    (hb : b ∈ T.bags) {G : Polyhedra.Digraph v b.edges} (he : b.rep = .cographic v G)
    {l : Link} (hl : VirtualTriangle (starRefinement_aux_out O T)
      (starRefinement_aux_materialize O T b) l) :
    StarRefinement.CoherentStar G (b.label ⁻¹' l.D) := by
  obtain ⟨hl,hi,h3⟩ := hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have star := ht.2 b hb
  rw [he] at star
  exact (star k hk (hi.imp Eq.symm Eq.symm) h3).2.2

private theorem starRefinement_aux_oldBag (ho : O.Valid n false) (ht : T.proper n)
    {seen} (ref : StarRefinement.Refinement n (starRefinement_aux_tree O) T seen)
    {a : Bag} (ha : a ∈ O.bags) (hb : starRefinement_aux_bag a ∈ T.bags) :
    starRefinement_aux_goodBag O T (starRefinement_aux_bag a) := by
  obtain ⟨tu,N,cm,kind,ends⟩ := ho.2.2 a ha
  have back (l) (hl : l ∈ (starRefinement_aux_out O T).links)
      (hi : l.atBag (starRefinement_aux_materialize O T (starRefinement_aux_bag a)))
      (pos : 0 < l.keys.length) : ∃ k ∈ O.links, k.atBag a ∧ l.keys = k.keys := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨k,hk,he,eq⟩ := LaminarTrees.kept_link (starRefinement_aux_labelling ho.1)
      ht.2.1 ref.2.1 (List.mem_map_of_mem ha) hb hj (hi.imp Eq.symm Eq.symm) pos
    obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hk
    exact ⟨j',hj',he.imp Eq.symm Eq.symm,eq⟩
  have tri (l) (hl : VirtualTriangle (starRefinement_aux_out O T)
      (starRefinement_aux_materialize O T (starRefinement_aux_bag a)) l) :
      ∃ k, VirtualTriangle O a k ∧ l.D = k.D := by
    obtain ⟨k,hk,he,eq⟩ := back _ hl.1 hl.2.1 (by rw [hl.2.2]; decide)
    exact ⟨k,⟨hk,he,eq ▸ hl.2.2⟩,by simp [Link.D,eq]⟩
  have data := starRefinement_aux_data_init ho.1 ha
  have info : BagKind (starRefinement_aux_out O T)
      (starRefinement_aux_materialize O T (starRefinement_aux_bag a)) N true := by
    let c := starRefinement_aux_materialize O T (starRefinement_aux_bag a)
    have equal : ∀ z, c.A *ᵥ z = 0 ↔ a.A *ᵥ z = 0 := by
      unfold c starRefinement_aux_materialize
      rw [data]
      exact fun _ ↦ Iff.rfl
    have eq : c.kind = a.kind := congrArg starRefinement_aux_data.kind data
    change BagKind _ c N true
    unfold BagKind at kind ⊢
    rw [eq]
    cases h : a.kind with
    | graphic v G =>
      rw [h] at kind
      refine ⟨⟨kind.1.1,fun z ↦ (equal z).trans (kind.1.2 z)⟩,?_⟩
      intro l hl
      obtain ⟨k,hk,hd⟩ := tri _ hl
      rw [hd]
      exact kind.2 k hk
    | cographic v G =>
      rw [h] at kind
      refine ⟨⟨kind.1.1,kind.1.2.1,fun z ↦ (equal z).trans (kind.1.2.2 z)⟩,?_⟩
      intro l hl
      obtain ⟨k,hk,hd⟩ := tri _ hl
      refine ⟨(kind.2 k hk).1,(equal _).mpr ?_,fun _ ↦ starRefinement_aux_coherent
        (starRefinement_aux_stars ref.1 hb (by simp [starRefinement_aux_bag,h]) hl)⟩
      rw [hd]
      exact (kind.2 k hk).2.1
    | sporadic cls =>
      rw [h] at kind
      refine ⟨kind.1,kind.2.1,?_⟩
      intro l hl hi
      by_cases hne : 0 < l.keys.length
      · obtain ⟨k,hk,he,eq⟩ := back l hl hi hne
        rw [eq]
        exact kind.2.2 k hk he
      omega
  have rep : ColumnMatroid (starRefinement_aux_materialize O T (starRefinement_aux_bag a)).A N := by
    unfold starRefinement_aux_materialize
    rw [data]
    exact cm
  have tu' : TU (starRefinement_aux_materialize O T (starRefinement_aux_bag a)).A := by
    unfold starRefinement_aux_materialize
    rw [data]
    exact tu
  refine ⟨tu',N,rep,info,?_⟩
  intro l hl hi
  by_cases hne : 0 < l.keys.length
  · obtain ⟨k,hk,he,eq⟩ := back l hl hi hne
    change SeparatorEnd N (a.label ⁻¹' l.D) ∧ 2 * l.keys.length + 1 ≤ a.cols
    rw [show l.D = k.D by simp [Link.D,eq],eq]
    exact ends _ hk he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have hj : k.incident (starRefinement_aux_bag a).id := hi.imp Eq.symm Eq.symm
  have len : k.keys.length = 0 := Nat.eq_zero_of_not_pos hne
  have sz := (port_size ht hb (port_mem.mpr ⟨hk,hj⟩)).1
  apply starRefinement_aux_realEnd O rep.1 ht.2.1 hb hk hj
  simpa [StarRefinement.ProperEnd,len] using sz

private def starRefinement_aux_simple (O : SignedTree) (T : StarRefinement.SumTree) : Prop :=
  ∀ b ∈ T.bags, ¬ starRefinement_aux_keep O b → b.isCographic →
    ∀ M, b.represents M → GoodSimplification M

private theorem starRefinement_aux_valid (ho : O.Valid n false) (ht : T.proper n)
    {seen} (ref : StarRefinement.Refinement n (starRefinement_aux_tree O) T seen)
    (simple : starRefinement_aux_simple O T) :
    (starRefinement_aux_out O T).Valid n true := by
  refine ⟨starRefinement_aux_labelled O ht.1 ht.2.1,starRefinement_aux_shores O ht,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  by_cases old : starRefinement_aux_keep O b
  · obtain ⟨c,hc,rfl⟩ := old
    exact starRefinement_aux_oldBag ho ht ref hc hb
  obtain ⟨N,rep,hp⟩ := ht.2.2.1 b hb
  have star := ref.1.2 b hb
  have hnew : b ∉ (starRefinement_aux_tree O).bags := fun he ↦ old (List.mem_map.mp he)
  have ends : ∀ l ∈ (starRefinement_aux_out O T).links,
      l.atBag (starRefinement_aux_materialize O T b) →
        ProperAt (starRefinement_aux_materialize O T b) N l := by
    intro l hl hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    have inc : k.incident b.id := hi.imp Eq.symm Eq.symm
    exact starRefinement_aux_realEnd O rep.1 ht.2.1 hb hk inc (hp k hk inc)
  let c := starRefinement_aux_materialize O T b
  have data : starRefinement_aux_dataOf O b = starRefinement_aux_generate b.rep := by
    rw [starRefinement_aux_dataOf,dite_eq_right old]
  have mat := rep.2
  have kind : BagKind (starRefinement_aux_out O T) c N true := by
    have eq : c.kind = (starRefinement_aux_generate b.rep).kind :=
      congrArg starRefinement_aux_data.kind data
    unfold BagKind
    rw [eq]
    cases he : b.rep with
    | matrix r A => rw [he] at star; exact (hnew star).elim
    | graphic v G =>
      rw [he] at star
      have e : BagModel.Circulations c.A G := by
        unfold c starRefinement_aux_materialize
        rw [data,he]
        exact starRefinement_aux_circulations G
      refine ⟨⟨(star hnew).1,e⟩,?_⟩
      rintro l ⟨hl,hi,h3⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
      exact (star hnew).2 k hk (hi.imp Eq.symm Eq.symm) h3
    | cographic v G =>
      rw [he] at star
      have cg : b.isCographic := by simp [StarRefinement.Bag.isCographic,he]
      obtain ⟨_,_,⟨_,hist⟩,_⟩ := ref.2.2.2
      obtain ⟨_,k,hk,hi,h3⟩ := (new_marked hist (starRefinement_aux_proper ho) _ hb cg).resolve_left hnew
      obtain ⟨con,loopless,_,p,_⟩ := star k hk hi h3
      have e : LaminarTrees.Tensions c.A G := by
        unfold c starRefinement_aux_materialize
        rw [data,he]
        exact starRefinement_aux_block_eq G
      refine ⟨⟨starRefinement_aux_arcs con ⟨p⟩ loopless,loopless,e⟩,?_⟩
      intro l hl
      have s := starRefinement_aux_stars ref.1 hb he hl
      exact ⟨simple b hb old cg N rep,(e _).mpr (starRefinement_aux_indicator s),
        fun _ ↦ starRefinement_aux_coherent s⟩
  suffices h : TU c.A ∧ ColumnMatroid c.A N from ⟨h.1,N,h.2,kind,ends⟩
  unfold c starRefinement_aux_materialize
  rw [data]
  cases he : b.rep with
  | matrix r A => rw [he] at star; exact (hnew star).elim
  | graphic v G =>
    rw [he] at mat
    exact ⟨Polyhedra.incidence_tu G,rep.1,mat⟩
  | cographic v G =>
    rw [he] at mat
    obtain ⟨tu,r,_⟩ := LaminarTrees.tension_spec G (M := N) ⟨rep.1,mat⟩
    exact ⟨tu,r⟩

end StarValid

section StarConnectivity

open Set Submodule Module
open StarRefinement (cut)
open private VertexConnected surviving singleton_crosses eq_on_paths singleton_cut_lower core_min_edges
  from GroupOptimization.TU.StarRefinement

variable {v e : ℕ} {G : Polyhedra.Digraph v e} {X Y : Set (Fin e)}
  {a b c : Fin v} {D : Set (Fin v)}

private def starRefinement_aux_touch (G : Polyhedra.Digraph v e) (X : Set (Fin e))
    (a : Fin v) : Prop := ∃ i ∈ X, i ∈ cut G {a}

private def starRefinement_aux_mix (G : Polyhedra.Digraph v e) (X : Set (Fin e)) :=
  {a | starRefinement_aux_touch G X a ∧ starRefinement_aux_touch G Xᶜ a}

private theorem starRefinement_aux_outside (hs : StarRefinement.SimpleGraphDisplay G)
    (hd : D.ncard ≤ 2) {j : ℕ} (hj : j ≤ 2) (hex : j ≤ X.ncard) (hD : D.ncard < j ∨ j = 2) :
    ∃ a ∉ D, starRefinement_aux_touch G X a := by
  by_contra! h
  have ends (i) (hi : i ∈ X) : G.tail i ∈ D ∧ G.head i ∈ D :=
    ⟨Classical.byContradiction fun hn ↦ h _ hn ⟨i,hi,(singleton_crosses hs.1 _ _).mpr (.inl rfl)⟩,
     Classical.byContradiction fun hn ↦ h _ hn ⟨i,hi,(singleton_crosses hs.1 _ _).mpr (.inr rfl)⟩⟩
  have all (i) (hi : i ∈ X) : D = {G.tail i,G.head i} := by
    symm
    apply eq_of_subset_of_ncard_le (by
      exact insert_subset (ends i hi).1 (singleton_subset_iff.mpr (ends i hi).2))
    rw [ncard_pair (hs.1 i)]
    exact hd
  rcases hD with hD|rfl
  · obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (s := X) (by omega)
    rw [all i hi,ncard_pair (hs.1 i)] at hD
    omega
  · have bound : X.ncard ≤ 1 := by
      apply ncard_le_one_iff_subsingleton.mpr
      intro i hi j hj
      have a := ends j hj
      rw [all i hi] at a
      simp only [mem_insert_iff,mem_singleton_iff] at a
      apply hs.2 i j
      unfold StarRefinement.sameEnds
      have := hs.1 j
      grind
    omega

private theorem starRefinement_aux_boundary (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) {j : ℕ} (hj : j ≤ 2)
    (hx : j ≤ X.ncard) (hy : j ≤ Xᶜ.ncard) :
    ¬ ((starRefinement_aux_mix G X).ncard ≤ 2 ∧
        ((starRefinement_aux_mix G X).ncard < j ∨ j = 2)) := by
  rintro ⟨hd,hj'⟩
  obtain ⟨a,ha,tx⟩ := starRefinement_aux_outside hs hd hj hx hj'
  obtain ⟨b,hb,ty⟩ := starRefinement_aux_outside hs hd hj hy hj'
  have path := hc _ hd a ha b hb
  have eq : starRefinement_aux_touch G X a = starRefinement_aux_touch G X b := by
    apply eq_on_paths (starRefinement_aux_touch G X) _ path
    intro i hi
    by_cases h : i ∈ X
    · apply propext
      exact iff_of_true ⟨i,h,(singleton_crosses hs.1 _ _).mpr (.inl rfl)⟩
        ⟨i,h,(singleton_crosses hs.1 _ _).mpr (.inr rfl)⟩
    · apply propext
      exact iff_of_false (fun t ↦ hi.1 ⟨t,i,h,(singleton_crosses hs.1 _ _).mpr (.inl rfl)⟩)
        (fun t ↦ hi.2 ⟨t,i,h,(singleton_crosses hs.1 _ _).mpr (.inr rfl)⟩)
  exact hb ⟨eq ▸ tx,ty⟩

private theorem starRefinement_aux_escape (hs : StarRefinement.SimpleGraphDisplay G) (hv : 4 ≤ v)
    (hc : VertexConnected G) (hd : D.ncard ≤ 2) (ha : a ∉ D) :
    ∃ i ∈ surviving G D, i ∈ cut G {a} := by
  have hcard : D.ncard + Dᶜ.ncard = v := by simpa using D.ncard_add_ncard_compl
  obtain ⟨x,y,hx,hy,hne⟩ := (one_lt_ncard_iff (s := Dᶜ) (Set.toFinite _)).mp (by omega)
  by_contra! miss
  have sep (b) (hb : b ∈ Dᶜ) : a = b := by
    have he : (a = a) = (b = a) := by
      refine eq_on_paths (fun z ↦ z = a) ?_ (hc _ hd a ha b hb)
      intro i hi
      have h := mt (singleton_crosses hs.1 a i).mpr (miss i hi)
      exact propext (iff_of_false (fun x ↦ h (.inl x)) (fun x ↦ h (.inr x)))
    exact (Eq.mp he rfl).symm
  exact hne ((sep x hx).symm.trans (sep y hy))

private def starRefinement_aux_unit (u : Fin v) : Fin v → ℚ :=
  fun t ↦ if u = t then 1 else 0

private abbrev starRefinement_aux_span (G : Polyhedra.Digraph v e) (X : Set (Fin e)) :=
  Submodule.span ℚ ((overQ G.incidence).col '' X)

private theorem starRefinement_aux_column (G : Polyhedra.Digraph v e) {i : Fin e} (h : i ∈ X) :
    starRefinement_aux_unit (G.head i) - starRefinement_aux_unit (G.tail i) ∈
      starRefinement_aux_span G X := by
  apply subset_span
  refine ⟨i,h,?_⟩
  ext j
  simp [Matrix.col,overQ,Polyhedra.Digraph.incidence,starRefinement_aux_unit,apply_ite Int.cast]

private theorem starRefinement_aux_path (X : Set (Fin e)) (h : G.joined (surviving G D) a b) :
    ∃ x ∈ starRefinement_aux_span G X, ∃ y ∈ starRefinement_aux_span G Xᶜ,
      x + y = starRefinement_aux_unit b - starRefinement_aux_unit a ∧ ∀ t ∈ D, x t = 0 := by
  induction h with
  | rel u w h =>
    obtain ⟨i,hi,rfl,rfl⟩ := h
    by_cases he : i ∈ X
    · refine ⟨_,starRefinement_aux_column G he,0,zero_mem _,add_zero _,?_⟩
      intro t ht
      have ht' : G.tail i ≠ t := fun e ↦ hi.1 (e.symm ▸ ht)
      have hh' : G.head i ≠ t := fun e ↦ hi.2 (e.symm ▸ ht)
      simp [starRefinement_aux_unit,ht',hh']
    · exact ⟨0,zero_mem _,_,starRefinement_aux_column G (show i ∈ Xᶜ from he),
        zero_add _,fun _ _ ↦ rfl⟩
  | refl => exact ⟨0,zero_mem _,0,zero_mem _,by simp,fun _ _ ↦ rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨x,hx,y,hy,eq,hz⟩ := ih
    exact ⟨-x,neg_mem hx,-y,neg_mem hy,by rw [← neg_add,eq,neg_sub],fun t ht ↦ by simp [hz t ht]⟩
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨x,hx,y,hy,eq,hz⟩ := ih
    obtain ⟨z,hz',w,hw,eq',hp⟩ := ih'
    exact ⟨x+z,add_mem hx hz',y+w,add_mem hy hw,by rw [add_add_add_comm,eq,eq']; abel,
      fun t ht ↦ by simp [hz t ht,hp t ht]⟩

private def starRefinement_aux_reach (G : Polyhedra.Digraph v e) (X : Set (Fin e))
    (a : Fin v) (D : Set (Fin v)) :=
  ∃ i ∈ X, i ∈ cut G {a} ∧ i ∈ surviving G D

private theorem starRefinement_aux_neighbour (hs : StarRefinement.SimpleGraphDisplay G)
    (h : starRefinement_aux_reach G X a D) :
    ∃ b ∉ insert a D, starRefinement_aux_unit b - starRefinement_aux_unit a ∈
      starRefinement_aux_span G X := by
  obtain ⟨i,hi,ha,ht,hh⟩ := h
  rcases (singleton_crosses hs.1 _ _).mp ha with e|e
  · subst a
    exact ⟨_,by simp [Ne.symm (hs.1 i),hh],starRefinement_aux_column G hi⟩
  · subst a
    exact ⟨G.tail i,by simp [hs.1 i,ht],by simpa using neg_mem (starRefinement_aux_column G hi)⟩

private theorem starRefinement_aux_common (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (hd : D.ncard ≤ 1)
    (hx : starRefinement_aux_reach G X a D) (hy : starRefinement_aux_reach G Xᶜ a D) :
    ∃ z ∈ starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ,
      z a = 1 ∧ ∀ t ∈ D, z t = 0 := by
  obtain ⟨u,hu,ux⟩ := starRefinement_aux_neighbour hs hx
  obtain ⟨w,hw,wy⟩ := starRefinement_aux_neighbour hs hy
  have size : (insert a D).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by omega)
  obtain ⟨x,xm,y,ym,he,hz⟩ := starRefinement_aux_path X (hc _ size u hu w hw)
  refine ⟨-(x+(starRefinement_aux_unit u - starRefinement_aux_unit a)),⟨neg_mem (add_mem xm ux),?_⟩,?_,?_⟩
  · rw [show -(x+(starRefinement_aux_unit u - starRefinement_aux_unit a)) =
        y - (starRefinement_aux_unit w - starRefinement_aux_unit a) by
        rw [eq_sub_iff_add_eq.mp he |>.symm]; abel]
    exact sub_mem ym wy
  · have := (not_or.mp (show ¬(u=a ∨ u ∈ D) from hu)).1
    simp [starRefinement_aux_unit,hz a (Set.mem_insert _ _),this]
  · intro t ht
    have ne : u ≠ t := fun h ↦ hu (.inr (h.symm ▸ ht))
    have ha : a ∉ D := by
      obtain ⟨i,_,hi,hl,hr⟩ := hx
      rcases (singleton_crosses hs.1 _ _).mp hi with he|he
      · exact he ▸ hl
      · exact he ▸ hr
    have neq : a ≠ t := fun h ↦ ha (h.symm ▸ ht)
    simp [starRefinement_aux_unit,hz t (Set.mem_insert_of_mem _ ht),ne,neq]

private theorem starRefinement_aux_emptyReach (h : starRefinement_aux_touch G X a) :
    starRefinement_aux_reach G X a ∅ := by
  obtain ⟨i,hx,hi⟩ := h
  exact ⟨i,hx,hi,by simp [surviving]⟩

private theorem starRefinement_aux_nonzero (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (ha : a ∈ starRefinement_aux_mix G X) :
    ∃ z ∈ starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ,
      z a = 1 ∧ z ≠ 0 := by
  obtain ⟨z,hz,h,_⟩ := starRefinement_aux_common hs hc (by simp)
    (starRefinement_aux_emptyReach ha.1) (starRefinement_aux_emptyReach ha.2)
  exact ⟨z,hz,h,fun e ↦ by simp [e] at h⟩

private theorem starRefinement_aux_rankTwo (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (hb : b ∈ starRefinement_aux_mix G X)
    (hx : starRefinement_aux_reach G X a {b}) (hy : starRefinement_aux_reach G Xᶜ a {b}) :
    2 ≤ finrank ℚ ↥(starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ) := by
  obtain ⟨z,hz,hz₁,hn⟩ := starRefinement_aux_nonzero hs hc hb
  obtain ⟨w,hw,hw₁,hw₀⟩ := starRefinement_aux_common hs hc (by simp) hx hy
  have wh : w ≠ 0 := fun e ↦ by simp [e] at hw₁
  let V := starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ
  have pos : 0 < finrank ℚ V := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w,hw⟩,fun e ↦ wh (congrArg Subtype.val e)⟩
  by_contra! h
  have dim : finrank ℚ V = 1 := by change finrank ℚ V < 2 at h; omega
  have he : V = ℚ ∙ w := eq_span_singleton_of_mem_of_finrank_eq_one dim hw wh
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (he ▸ (show z ∈ V from hz) : z ∈ ℚ ∙ w)
  have eq := congrFun ht b
  simp [hw₀ b (mem_singleton _),hz₁] at eq

private theorem starRefinement_aux_avoidPair {u w : Fin v}
    (hs : StarRefinement.SimpleGraphDisplay G)
    (t : starRefinement_aux_touch G X a) (hu : a ≠ u) (hw : a ≠ w) (he : u ≠ w) :
    starRefinement_aux_reach G X a {u} ∨ starRefinement_aux_reach G X a {w} := by
  obtain ⟨i,hi,hc⟩ := t
  have d : i ∈ surviving G {u} ∨ i ∈ surviving G {w} := by
    have := (singleton_crosses hs.1 _ _).mp hc
    simp only [surviving,mem_ofPred_eq,mem_singleton_iff]
    grind
  exact d.imp (fun h ↦ ⟨i,hi,hc,h⟩) (fun h ↦ ⟨i,hi,hc,h⟩)

private theorem starRefinement_aux_mixedRank (hs : StarRefinement.SimpleGraphDisplay G)
    (hv : 4 ≤ v) (hc : VertexConnected G) (hm : 2 < (starRefinement_aux_mix G X).ncard) :
    2 ≤ finrank ℚ ↥(starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ) := by
  obtain ⟨a,u,w,ha,hu,hw,au,aw,uw⟩ := (two_lt_ncard_iff (Set.toFinite _)).mp hm
  obtain ⟨i,hi,he⟩ := starRefinement_aux_escape hs hv hc
    (D := {u,w}) (a := a) (by rw [ncard_pair uw]) (by simp [au,aw])
  have survive : i ∈ surviving G {u} ∧ i ∈ surviving G {w} := by
    simp [surviving] at hi ⊢
    tauto
  by_cases hx : i ∈ X
  · rcases starRefinement_aux_avoidPair hs ha.2 au aw uw with h|h
    · exact starRefinement_aux_rankTwo hs hc hu ⟨i,hx,he,survive.1⟩ h
    · exact starRefinement_aux_rankTwo hs hc hw ⟨i,hx,he,survive.2⟩ h
  · rcases starRefinement_aux_avoidPair hs ha.1 au aw uw with h|h
    · exact starRefinement_aux_rankTwo hs hc hu h ⟨i,hx,he,survive.1⟩
    · exact starRefinement_aux_rankTwo hs hc hw h ⟨i,hx,he,survive.2⟩

private theorem starRefinement_aux_graphicThree (hs : StarRefinement.SimpleGraphDisplay G)
    (hv : 4 ≤ v) (hc : VertexConnected G) {N : Matroid (Fin e)}
    (hE : N.E = univ) (hr : BinaryMatroids.Represents (overQ G.incidence) N) :
    BinaryMatroids.KConnected 3 N := by
  rintro j hj X ⟨hx,hn,hm,sep⟩
  have eq : N.E \ X = Xᶜ := by rw [hE,compl_eq_univ_sdiff]
  rw [eq] at hm
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (starRefinement_aux_span G X)
    (starRefinement_aux_span G Xᶜ)
  have sup : starRefinement_aux_span G X ⊔ starRefinement_aux_span G Xᶜ =
      starRefinement_aux_span G univ := by
    rw [starRefinement_aux_span,starRefinement_aux_span,← span_union,← image_union,union_compl_self]
  rw [sup] at dim
  unfold BinaryMatroids.connectivity at sep
  rw [BinaryMatroids.rank_columns hr hx,BinaryMatroids.rank_columns hr sdiff_subset,
    BinaryMatroids.rank_columns hr Subset.rfl,eq,hE] at sep
  have h : finrank ℚ ↥(starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ) < j := by
    unfold starRefinement_aux_span at dim ⊢
    omega
  have mix := starRefinement_aux_boundary hs hc (by omega) hn hm
  by_cases two : j = 2
  · have large : 2 < (starRefinement_aux_mix G X).ncard :=
      lt_of_not_ge fun h ↦ mix ⟨h,Or.inr two⟩
    have := starRefinement_aux_mixedRank hs hv hc large
    omega
  have many : (starRefinement_aux_mix G X).ncard ≠ 0 := fun e ↦
    mix ⟨by omega,Or.inl (by omega)⟩
  obtain ⟨a,ha⟩ := Set.nonempty_of_ncard_ne_zero many
  obtain ⟨z,hz,_,ne⟩ := starRefinement_aux_nonzero hs hc ha
  have pos : 0 < finrank ℚ ↥(starRefinement_aux_span G X ⊓ starRefinement_aux_span G Xᶜ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z,hz⟩,fun e ↦ ne (congrArg Subtype.val e)⟩
  omega

end StarConnectivity

section StarCuts

open Set
open StarRefinement (cut signed)
open private classSum gradient dual_three core_connected cographic_unique core_min_edges
  from GroupOptimization.TU.StarRefinement

variable {v e w m : ℕ} {G : Polyhedra.Digraph v e} {H : Polyhedra.Digraph w m}
  {f : Fin e ↪ Fin m}

private theorem starRefinement_aux_signBit (z : ZMod 2) (b : Bool) : signed b z = z := by
  exact (by decide : ∀ (b : Bool) (z : ZMod 2), signed b z = z) b z

private theorem starRefinement_aux_cutBit (G : Polyhedra.Digraph v e) (X : Set (Fin e)) :
    (∃ A, cut G A = X) ↔ ∃ p : Fin v → ZMod 2, ∀ i,
      X.indicator (fun _ ↦ (1 : ZMod 2)) i = p (G.head i) - p (G.tail i) := by
  constructor
  · rintro ⟨A,rfl⟩
    refine ⟨A.indicator (fun _ ↦ 1),fun i ↦ ?_⟩
    by_cases ht : G.tail i ∈ A <;> by_cases hh : G.head i ∈ A <;>
      simp [Set.indicator,cut,ht,hh]
  · rintro ⟨p,hp⟩
    refine ⟨{a | p a = 1},?_⟩
    ext i
    have eq := hp i
    simp only [cut,mem_ofPred_eq,Set.indicator] at eq ⊢
    generalize p (G.head i) = a, p (G.tail i) = b at eq ⊢
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    by_cases hi : i ∈ X <;> simp only [hi, ite_true, ite_false] at eq ⊢ <;>
      rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> revert eq <;> decide

private def starRefinement_aux_correspond (G : Polyhedra.Digraph v e) (H : Polyhedra.Digraph w m)
    (f : Fin e ↪ Fin m) : Prop :=
  ∀ X, (∃ A, cut G A = X) ↔ ∃ B, cut H B = f '' X

private theorem starRefinement_aux_liftCut (h : starRefinement_aux_correspond G H f)
    (A : Set (Fin v)) : ∃ B, cut H B = f '' cut G A :=
  (h _).mp ⟨A,rfl⟩

private theorem starRefinement_aux_dropCut (h : starRefinement_aux_correspond G H f)
    {B : Set (Fin w)} (hs : cut H B ⊆ range f) : ∃ A, cut H B = f '' cut G A := by
  obtain ⟨A,ha⟩ := (h (f ⁻¹' cut H B)).mpr ⟨B,(image_preimage_eq_of_subset hs).symm⟩
  exact ⟨A,by rw [ha,image_preimage_eq_of_subset hs]⟩

private theorem starRefinement_aux_chosen {b : StarRefinement.Bag} {K : StarRefinement.Core b}
    (hk : K.models) : ∃ f : Fin K.edges ↪ Fin b.edges, ∀ j, K.cls (f j) = some j := by
  choose g hg using hk.2.2.2.2.1
  exact ⟨⟨g,fun i j eq ↦ Option.some.inj ((hg i).symm.trans (eq ▸ hg j))⟩,hg⟩

private theorem starRefinement_aux_corresponds {b : StarRefinement.Bag} {K : StarRefinement.Core b}
    (hk : K.models) (hi : Function.Injective b.label) {H : Polyhedra.Digraph w b.edges}
    (he : b.rep = .cographic w H) {f : Fin K.edges ↪ Fin b.edges}
    (hf : ∀ j, K.cls (f j) = some j) : starRefinement_aux_correspond K.graph H f := by
  intro X
  rw [starRefinement_aux_cutBit,starRefinement_aux_cutBit]
  let y := (f '' X).indicator (fun _ ↦ (1 : ZMod 2))
  let x := Function.extend b.label y (fun _ ↦ 0)
  have hx (i) : x (b.label i) = y i := hi.extend_apply y _ i
  have sum (j) : classSum K y j = X.indicator (fun _ ↦ 1) j := by
    unfold classSum
    rw [Finset.sum_eq_single (f j)]
    · simp [hf,starRefinement_aux_signBit,y,Set.indicator]
    · intro i _ hne
      by_cases h : i ∈ f '' X
      · obtain ⟨k,_,rfl⟩ := h
        simp [hf,show k ≠ j by exact fun e ↦ hne (congrArg f e)]
      · simp [y,h,starRefinement_aux_signBit]
    · simp
  have eq := K.binary_model hk hi x
  simp only [StarRefinement.Bag.allows,he,hx,starRefinement_aux_signBit,sum] at eq
  exact eq.symm

private theorem starRefinement_aux_embed {N : Matroid (Fin e)} (f : Fin e ↪ Fin m)
    (h : BinaryMatroids.KConnected 3 N) : BinaryMatroids.KConnected 3 (N.mapEmbedding f) := by
  rintro j hj Y ⟨hs,h₁,h₂,sep⟩
  change Y ⊆ f '' N.E at hs
  obtain ⟨X,hx,rfl⟩ := subset_image_iff.mp hs
  have hd : (N.mapEmbedding f).E \ f '' X = f '' (N.E \ X) :=
    (Set.image_sdiff f.injective _ _).symm
  have hr (Z : Set (Fin e)) (hz : Z ⊆ N.E) :
      BinaryMatroids.rank (N.mapEmbedding f) (f '' Z) = BinaryMatroids.rank N Z :=
    congrArg ENat.toNat (N.eRk_map f.injective.injOn hz)
  rw [f.injective.injOn.ncard_image] at h₁
  rw [hd,f.injective.injOn.ncard_image] at h₂
  unfold BinaryMatroids.connectivity at sep
  rw [hd,hr _ hx,hr _ sdiff_subset,show (N.mapEmbedding f).E = f '' N.E from rfl,
    hr _ Subset.rfl] at sep
  exact h j hj X ⟨hx,h₁,h₂,sep⟩

private theorem starRefinement_aux_matroid {N : Matroid (Fin e)} {M : Matroid (Fin m)}
    (u : Fin v) (hc : G.Connected) (a : Fin w) (hd : H.Connected)
    (hg : N.E = univ) (hr : BinaryMatroids.Represents (overQ G.incidence) N.dual)
    (hh : M.E = univ) (ht : BinaryMatroids.Represents (overQ H.incidence) M.dual)
    (h : starRefinement_aux_correspond G H f) : N.mapEmbedding f = M.restrict (range f) := by
  have ground : (N.mapEmbedding f).E = range f := by
    change f '' N.E = range f
    rw [hg,image_univ]
  refine Matroid.ext_indep ground ?_
  intro X hX
  have sub : X ⊆ range f := ground ▸ hX
  rw [Matroid.mapEmbedding_indep_iff,Matroid.restrict_indep_iff,and_iff_left sub,and_iff_left sub]
  apply not_iff_not.mp
  rw [Matroid.not_indep_iff (show f ⁻¹' X ⊆ N.E by simp [hg]),
    Matroid.not_indep_iff (show X ⊆ M.E by simp [hh]),
    StarRefinement.cographic_dep_iff_cut u hc hg hr,StarRefinement.cographic_dep_iff_cut a hd hh ht]
  constructor
  · rintro ⟨A,ne,hs⟩
    obtain ⟨B,hb⟩ := starRefinement_aux_liftCut h A
    exact ⟨B,hb.symm ▸ ne.image f,hb.symm ▸ image_subset_iff.mpr hs⟩
  · rintro ⟨B,ne,hs⟩
    obtain ⟨A,ha⟩ := starRefinement_aux_dropCut h (hs.trans sub)
    rw [ha] at ne hs
    exact ⟨A,Set.image_nonempty.mp ne,image_subset_iff.mp hs⟩

private theorem starRefinement_aux_classEq {b : StarRefinement.Bag} {K : StarRefinement.Core b}
    {f : Fin K.edges ↪ Fin b.edges} (hf : ∀ j, K.cls (f j) = some j)
    {M : Matroid (Fin b.edges)}
    (hc : ∀ i j, K.cls i ≠ none → (K.cls i = K.cls j ↔ i = j ∨ M.IsCircuit {i,j}))
    (i : Fin b.edges) (j : Fin K.edges) :
    K.cls i = some j ↔ i = f j ∨ M.IsCircuit {i,f j} := by
  rw [← hf,eq_comm,hc _ _ (by rw [hf]; simp),eq_comm (a := f j) (b := i),Set.pair_comm]

private theorem starRefinement_aux_good {b : StarRefinement.Bag} {K : StarRefinement.Core b}
    (hk : K.models) (hi : Function.Injective b.label) {H : Polyhedra.Digraph w b.edges}
    (he : b.rep = .cographic w H) (hd : H.Connected) (M : Matroid (Fin b.edges))
    (hm : b.represents M) : GoodSimplification M := by
  obtain ⟨f,hf⟩ := starRefinement_aux_chosen hk
  obtain ⟨N,hn,loop,cls⟩ := hk.2.2.2.2.2.1
  obtain rfl := cographic_unique he hm hn
  have hh := starRefinement_aux_classEq hf cls
  refine ⟨range f,by simp [hm.1],?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩ h
    have := (loop _).mpr h
    rw [hf] at this
    contradiction
  · intro i _ h
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (mt (loop i).mp h)
    refine ⟨f j,⟨mem_range_self j,(hh i j).mp hj⟩,?_⟩
    rintro _ ⟨⟨k,rfl⟩,e⟩
    exact congrArg f (Option.some.inj (((hh i k).mpr e).symm.trans hj))
  · have hv := hk.2.1
    have hs := hk.2.2.1
    have hc := hk.2.2.2.1
    have size := (core_min_edges hv hs hc).1
    obtain ⟨D,⟨gd,rep⟩,_⟩ := BinaryMatroids.exists_column_matroid (overQ K.graph.incidence) univ
    have three := starRefinement_aux_graphicThree hs hv hc gd rep
    have req : BinaryMatroids.Represents (overQ H.incidence) M.dual := by
      simpa only [he] using! hm.2
    have eq := starRefinement_aux_matroid (N := D.dual) ⟨0,by omega⟩ (core_connected hk)
      (H.tail (f ⟨0,by omega⟩)) hd gd (by rwa [Matroid.dual_dual]) hm.1 req
      (starRefinement_aux_corresponds hk hi he hf)
    refine ⟨?_,eq ▸ starRefinement_aux_embed f (dual_three three)⟩
    change 4 ≤ (range f).ncard
    rw [← image_univ,f.injective.injOn.ncard_image]
    simpa using (show 4 ≤ K.edges by omega)

end StarCuts

section StarQuotient

open Set
open StarRefinement (cut)
open private VertexConnected surviving singleton_crosses eq_on_paths joined_same_side cut_compl
  from GroupOptimization.TU.StarRefinement

variable {v e w m : ℕ} {G : Polyhedra.Digraph v e} {H : Polyhedra.Digraph w m}
  {f : Fin e ↪ Fin m} {a b : Fin v} {B C : Set (Fin w)} {A D : Set (Fin v)}

private theorem starRefinement_aux_side (hc : VertexConnected G)
    (hd : D.ncard ≤ 2) (h : ∀ i ∈ surviving G D, i ∉ cut G A) {x y : Fin v}
    (hx : x ∉ D) (hy : y ∉ D) : x ∈ A ↔ y ∈ A := by
  apply Iff.of_eq
  exact eq_on_paths (fun i ↦ i ∈ A) (fun i hi ↦ propext (not_not.mp (h i hi))) (hc D hd x hx y hy)

private theorem starRefinement_aux_incident (hs : StarRefinement.SimpleGraphDisplay G)
    {i j : Fin e} (hi : i ∈ cut G {b}) (hj : j ∈ cut G {b})
    (hic : i ∈ surviving G D) (hjc : j ∈ surviving G D)
    (h : ∀ x ∉ insert b D, ∀ y ∉ insert b D, x ∈ A ↔ y ∈ A) :
    i ∈ cut G A ↔ j ∈ cut G A := by
  have endp (k) (hk : k ∈ cut G {b}) (hd : k ∈ surviving G D) :
      ∃ x ∉ insert b D, (k ∈ cut G A ↔ ¬(b ∈ A ↔ x ∈ A)) := by
    rcases (singleton_crosses hs.1 b k).mp hk with e|e
    · exact ⟨G.head k,by simp [← e,Ne.symm (hs.1 k),hd.2],by rw [← e]; rfl⟩
    · exact ⟨G.tail k,by simp [← e,hs.1 k,hd.1],by
        change ¬(G.tail k ∈ A ↔ G.head k ∈ A) ↔ _
        rw [e]; tauto⟩
  obtain ⟨x,hx,ex⟩ := endp i hi hic
  obtain ⟨y,hy,ey⟩ := endp j hj hjc
  rw [ex,ey,h x hx y hy]

private theorem starRefinement_aux_cross {i : Fin e}
    (hb : cut H B = f '' cut G A) : f i ∈ cut H B ↔ i ∈ cut G A := by rw [hb]; simp

private theorem starRefinement_aux_survive (hs : StarRefinement.SimpleGraphDisplay G)
    {i : Fin e} : i ∈ surviving G {a} ↔ i ∉ cut G {a} := by
  rw [singleton_crosses hs.1]
  simp [surviving]

private theorem starRefinement_aux_sameOnSurvivors (hs : StarRefinement.SimpleGraphDisplay G)
    (hb : cut H B = f '' cut G {a}) {i : Fin e} (hi : i ∈ surviving G {a}) :
    H.tail (f i) ∈ B ↔ H.head (f i) ∈ B :=
  not_not.mp (mt (starRefinement_aux_cross hb).mp ((starRefinement_aux_survive hs).mp hi))

private theorem starRefinement_aux_adjacent (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (h : starRefinement_aux_correspond G H f)
    (hb : cut H B = f '' cut G {a}) (hw : b ≠ a) {i j : Fin e}
    (hi : i ∈ cut G {b}) (hj : j ∈ cut G {b})
    (hic : i ∈ surviving G {a}) (hjc : j ∈ surviving G {a}) :
    H.tail (f i) ∈ B ↔ H.tail (f j) ∈ B := by
  obtain ⟨C,hc'⟩ := starRefinement_aux_liftCut h {b}
  have hs' : cut H (B ∩ C) ⊆ range f := by
    intro k hk
    by_contra miss
    have bt : H.tail k ∈ B ↔ H.head k ∈ B :=
      not_not.mp (show k ∉ cut H B by rw [hb]; exact fun e ↦ miss (image_subset_range _ _ e))
    have ct : H.tail k ∈ C ↔ H.head k ∈ C :=
      not_not.mp (show k ∉ cut H C by rw [hc']; exact fun e ↦ miss (image_subset_range _ _ e))
    exact hk (and_congr bt ct)
  obtain ⟨A,ha⟩ := starRefinement_aux_dropCut h hs'
  have inter (k) (hsu : k ∈ surviving G {a}) :
      k ∈ cut G A ↔ H.tail (f k) ∈ B ∧ k ∈ cut G {b} := by
    rw [← starRefinement_aux_cross ha,← starRefinement_aux_cross hc']
    change ¬(H.tail (f k) ∈ B ∧ H.tail (f k) ∈ C ↔ H.head (f k) ∈ B ∧ H.head (f k) ∈ C) ↔
      _ ∧ ¬(H.tail (f k) ∈ C ↔ H.head (f k) ∈ C)
    rw [← starRefinement_aux_sameOnSurvivors hs hb hsu]
    tauto
  have sep (k) (hk : k ∈ surviving G (insert b {a})) : k ∉ cut G A := by
    have sd : k ∈ surviving G {a} ∧ k ∈ surviving G {b} := by
      simp [surviving] at hk ⊢
      tauto
    rw [inter k sd.1]
    exact fun e ↦ (starRefinement_aux_survive hs).mp sd.2 e.2
  have e := starRefinement_aux_incident hs hi hj hic hjc
    (fun _ hx _ hy ↦ starRefinement_aux_side hc (by rw [ncard_pair hw]) sep hx hy)
  simpa only [inter i hic,inter j hjc,hi,hj,and_true] using e

private theorem starRefinement_aux_sideEq (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (h : starRefinement_aux_correspond G H f)
    (hb : cut H B = f '' cut G {a}) {i j : Fin e}
    (hi : i ∈ surviving G {a}) (hj : j ∈ surviving G {a}) :
    H.tail (f i) ∈ B ↔ H.tail (f j) ∈ B := by
  let P := fun b ↦ ∃ k ∈ surviving G {a}, k ∈ cut G {b} ∧ H.tail (f k) ∈ B
  have valid (k) (hk : k ∈ surviving G {a}) (b) (hbt : k ∈ cut G {b}) :
      P b ↔ H.tail (f k) ∈ B := by
    have hn : b ≠ a := fun e ↦ (starRefinement_aux_survive hs).mp hk (e ▸ hbt)
    exact ⟨fun ⟨l,hl,hlb,ht⟩ ↦ (starRefinement_aux_adjacent hs hc h hb hn hlb hbt hl hk).mp ht,
      fun ht ↦ ⟨k,hk,hbt,ht⟩⟩
  have ht (k) (hk : k ∈ surviving G {a}) := valid k hk _ ((singleton_crosses hs.1 _ k).mpr (.inl rfl))
  rw [← ht i hi,← ht j hj]
  apply Iff.of_eq
  refine eq_on_paths P ?_ (hc {a} (by simp) _ hi.1 _ hj.1)
  intro k hk
  exact propext ((ht k hk).trans (valid k hk _ ((singleton_crosses hs.1 _ k).mpr (.inr rfl))).symm)

private theorem starRefinement_aux_vertexShore (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (h : starRefinement_aux_correspond G H f) (a : Fin v) :
    ∃ B, cut H B = f '' cut G {a} ∧ ∀ i ∈ surviving G {a}, H.tail (f i) ∉ B ∧ H.head (f i) ∉ B := by
  obtain ⟨B,hb⟩ := starRefinement_aux_liftCut h {a}
  by_cases hit : ∃ i ∈ surviving G {a}, H.tail (f i) ∈ B
  · obtain ⟨i,hi,ht⟩ := hit
    refine ⟨Bᶜ,by rw [cut_compl,hb],?_⟩
    intro j hj
    have hj' := (starRefinement_aux_sideEq hs hc h hb hi hj).mp ht
    exact ⟨not_not.mpr hj',not_not.mpr ((starRefinement_aux_sameOnSurvivors hs hb hj).mp hj')⟩
  · push Not at hit
    exact ⟨B,hb,fun j hj ↦ ⟨hit j hj,mt (starRefinement_aux_sameOnSurvivors hs hb hj).mpr (hit j hj)⟩⟩

private theorem starRefinement_aux_part (hs : StarRefinement.SimpleGraphDisplay G)
    (hv : 4 ≤ v) (hc : VertexConnected G) (hd : H.Connected)
    (h : starRefinement_aux_correspond G H f) (x : Fin w) :
    (cut H {y | H.joined (range f)ᶜ x y}).Nonempty ∧
    cut H {y | H.joined (range f)ᶜ x y} ⊆ range f := by
  let C := {y | H.joined (range f)ᶜ x y}
  have same {B} (hb : cut H B ⊆ range f) (y) (hy : y ∈ C) : x ∈ B ↔ y ∈ B :=
    joined_same_side hb disjoint_compl_left hy
  constructor
  · obtain ⟨i,_,hi⟩ := starRefinement_aux_escape hs hv hc (D := ∅)
      (a := ⟨0,by omega⟩) (by simp) (by simp)
    obtain ⟨B,hb⟩ := starRefinement_aux_liftCut h {⟨0,by omega⟩}
    by_contra! hem
    have empty : cut H C ⊆ ∅ := by simp [C,hem]
    have all (y) : y ∈ C := (joined_same_side empty (Set.disjoint_empty _) (hd x y)).mp (.refl _)
    have sub : cut H B ⊆ range f := hb.symm ▸ image_subset_range _ _
    exact ((starRefinement_aux_cross hb).mpr hi) ((same sub _ (all _)).symm.trans (same sub _ (all _)))
  · intro i hi
    by_contra hn
    have edge : H.joined (range f)ᶜ (H.tail i) (H.head i) := .rel _ _ ⟨i,hn,rfl,rfl⟩
    exact hi ⟨fun ht ↦ .trans _ _ _ ht edge,fun hh ↦ .trans _ _ _ hh (.symm _ _ edge)⟩

private theorem starRefinement_aux_whole (hs : StarRefinement.SimpleGraphDisplay G)
    (hc : VertexConnected G) (h : starRefinement_aux_correspond G H f)
    (hb : cut H B = f '' cut G {a})
    (out : ∀ i ∈ surviving G {a}, H.tail (f i) ∉ B ∧ H.head (f i) ∉ B)
    (sub : C ⊆ B) (hne : (cut H C).Nonempty) (hr : cut H C ⊆ range f) :
    cut H C = cut H B := by
  obtain ⟨A,ha⟩ := starRefinement_aux_dropCut h hr
  have sep (i) (hi : i ∈ surviving G {a}) : i ∉ cut G A :=
    fun hit ↦ (starRefinement_aux_cross ha |>.mpr hit)
      (iff_of_false (mt (@sub _) (out i hi).1) (mt (@sub _) (out i hi).2))
  rw [ha] at hne
  obtain ⟨i,hi⟩ := Set.image_nonempty.mp hne
  have incl : cut G A ⊆ cut G {a} := by
    intro j hj
    exact not_not.mp (fun miss ↦ sep _ ((starRefinement_aux_survive hs).mpr miss) hj)
  have eq : cut G A = cut G {a} := by
    refine Set.Subset.antisymm incl ?_
    intro j hj
    apply (starRefinement_aux_incident hs (incl hi) hj (D := ∅)
      (by simp [surviving]) (by simp [surviving]) ?_).mp hi
    simpa using (fun u hu w hw ↦ starRefinement_aux_side hc (by simp) sep (x := u) (y := w) hu hw)
  rw [ha,hb,eq]

private theorem starRefinement_aux_contract (hs : StarRefinement.SimpleGraphDisplay G)
    (hv : 4 ≤ v) (hc : VertexConnected G) (hd : H.Connected)
    (h : starRefinement_aux_correspond G H f) :
    ∃ q : Fin w → Fin v, Function.Surjective q ∧
      (∀ x y, q x = q y ↔ H.joined (range f)ᶜ x y) ∧
      ∀ j, s(G.tail j,G.head j) = s(q (H.tail (f j)),q (H.head (f j))) := by
  choose Z hz out using starRefinement_aux_vertexShore hs hc h
  let C (x) := {y | H.joined (range f)ᶜ x y}
  have part (x) : (cut H (C x)).Nonempty ∧ cut H (C x) ⊆ range f :=
    starRefinement_aux_part hs hv hc hd h x
  have sub (a) {x} (hx : x ∈ Z a) : C x ⊆ Z a := by
    intro y hy
    exact (joined_same_side (show cut H (Z a) ⊆ range f by rw [hz]; exact image_subset_range _ _)
      disjoint_compl_left hy).mp hx
  have whole {a x} (hx : x ∈ Z a) : cut H (C x) = cut H (Z a) :=
    starRefinement_aux_whole hs hc h (hz a) (out a) (sub a hx) (part x).1 (part x).2
  have uniq {x a b} (ha : x ∈ Z a) (hb : x ∈ Z b) : a = b := by
    by_contra hn
    obtain ⟨i,hi,hit⟩ := starRefinement_aux_escape hs hv hc (D := {b}) (by simp) hn
    have hx := (starRefinement_aux_cross (hz a)).mpr hit
    rw [← whole ha,whole hb] at hx
    exact (starRefinement_aux_survive hs).mp hi ((starRefinement_aux_cross (hz b)).mp hx)
  have cross (j) : (H.tail (f j) ∈ Z (G.tail j) ∧ H.head (f j) ∈ Z (G.head j)) ∨
      (H.tail (f j) ∈ Z (G.head j) ∧ H.head (f j) ∈ Z (G.tail j)) := by
    have t := (starRefinement_aux_cross (hz (G.tail j)) (i := j)).mpr
      ((singleton_crosses hs.1 _ _).mpr (.inl rfl))
    have u := (starRefinement_aux_cross (hz (G.head j)) (i := j)).mpr
      ((singleton_crosses hs.1 _ _).mpr (.inr rfl))
    change ¬(_ ↔ _) at t u
    have nt : ¬(H.tail (f j) ∈ Z (G.tail j) ∧ H.tail (f j) ∈ Z (G.head j)) :=
      fun p ↦ hs.1 j (uniq p.1 p.2)
    have nu : ¬(H.head (f j) ∈ Z (G.tail j) ∧ H.head (f j) ∈ Z (G.head j)) :=
      fun p ↦ hs.1 j (uniq p.1 p.2)
    tauto
  have covers (x) : ∃ a, x ∈ Z a := by
    obtain ⟨i,hi⟩ := (part x).1
    obtain ⟨j,rfl⟩ := (part x).2 hi
    have endp (y) (hy : y ∈ C x) (a) (ha : y ∈ Z a) : ∃ b, x ∈ Z b :=
      ⟨a,sub a ha (.symm _ _ hy)⟩
    by_contra hn
    apply hi
    rcases cross j with ⟨ht,hu⟩|⟨ht,hu⟩ <;>
      exact iff_of_false (fun hy ↦ hn (endp _ hy _ ht)) (fun hy ↦ hn (endp _ hy _ hu))
  choose q hq using covers
  refine ⟨q,?_,?_,?_⟩
  · intro a
    obtain ⟨j,_,hj⟩ := starRefinement_aux_escape hs hv hc (a := a) (D := ∅) (by simp) (by simp)
    have ht := (starRefinement_aux_cross (hz a)).mpr hj
    by_contra hn
    exact ht (iff_of_false (fun e ↦ hn ⟨_,uniq (hq _) e⟩) (fun e ↦ hn ⟨_,uniq (hq _) e⟩))
  · intro x y
    refine ⟨fun e ↦ ?_,fun r ↦ uniq (sub _ (hq x) r) (hq y)⟩
    have hy : y ∈ Z (q x) := e.symm ▸ hq y
    obtain ⟨i,hi⟩ := (part x).1
    have he := hi
    rw [whole (hq x)] at he
    have hf := he
    rw [← whole hy] at hf
    have meet (z) (hx : z ∈ C x) (hy : z ∈ C y) : H.joined (range f)ᶜ x y :=
      .trans _ _ _ hx (.symm _ _ hy)
    by_cases ht : H.tail i ∈ Z (q x)
    · have hn : H.head i ∉ Z (q x) := fun h ↦ he (iff_of_true ht h)
      exact meet (H.tail i)
        (Classical.byContradiction fun t ↦ hi (iff_of_false t (mt (@sub _ _ (hq x) _) hn)))
        (Classical.byContradiction fun t ↦ hf (iff_of_false t (mt (@sub _ _ hy _) hn)))
    · exact meet (H.head i)
        (Classical.byContradiction fun t ↦ hi (iff_of_false (mt (@sub _ _ (hq x) _) ht) t))
        (Classical.byContradiction fun t ↦ hf (iff_of_false (mt (@sub _ _ hy _) ht) t))
  · intro j
    rw [Sym2.eq_iff]
    rcases cross j with ⟨ht,hu⟩|⟨ht,hu⟩
    · exact .inl ⟨uniq ht (hq _),uniq hu (hq _)⟩
    · exact .inr ⟨uniq hu (hq _),uniq ht (hq _)⟩

end StarQuotient

section StarRealization

open Set
open private cographic_unique core_min_edges from GroupOptimization.TU.StarRefinement

variable {O : SignedTree} {T : StarRefinement.SumTree} {n v : ℕ} {b : StarRefinement.Bag}
  {K : StarRefinement.Core b}

private def starRefinement_aux_core (K : StarRefinement.Core b) : Core :=
  ⟨K.verts,K.edges,K.graph,Function.extend b.label K.cls (fun _ ↦ none)⟩

private theorem starRefinement_aux_cls (K : StarRefinement.Core b) (hi : Function.Injective b.label)
    (i) : (starRefinement_aux_core K).cls (b.label i) = K.cls i :=
  hi.extend_apply K.cls (fun _ ↦ none) i

private theorem starRefinement_aux_cographic (ho : O.Valid n false) (T : StarRefinement.SumTree)
    {H : Polyhedra.Digraph v b.edges} (he : b.rep = .cographic v H)
    (hd : H.Connected) (hl : StarRefinement.Loopless H) (hv : Nonempty (Fin v))
    {M : Matroid (Fin b.edges)} (hm : b.represents M) :
    let c := starRefinement_aux_materialize O T b
    c.kind = .cographic v H ∧ DirectedCographic c H ∧ ColumnMatroid c.A M := by
  dsimp only [starRefinement_aux_materialize]
  by_cases h : starRefinement_aux_keep O b
  · obtain ⟨a,ha,rfl⟩ := h
    rw [starRefinement_aux_data_init ho.1 ha]
    obtain ⟨tu,N,rep,kind,_⟩ := ho.2.2 a ha
    obtain rfl := cographic_unique he hm (starRefinement_aux_rep tu rep kind)
    have same : a.kind = .cographic v H := by
      cases e : a.kind <;> simp [starRefinement_aux_bag,e] at he
      obtain ⟨rfl,rfl⟩ := he
      rfl
    unfold BagKind at kind
    rw [same] at kind
    exact ⟨same,kind.1,rep⟩
  · rw [starRefinement_aux_dataOf,dite_eq_right h,he]
    have hr := hm.2
    rw [he] at hr
    obtain ⟨_,rep,eq⟩ := LaminarTrees.tension_spec H (M := M) ⟨hm.1,hr⟩
    exact ⟨rfl,⟨starRefinement_aux_arcs hd hv hl,hl,eq⟩,rep⟩

private theorem starRefinement_aux_graphic (O : SignedTree) (T : StarRefinement.SumTree)
    {G : Polyhedra.Digraph v b.edges} (he : b.rep = .graphic v G) (hl : StarRefinement.Loopless G) :
    let c := starRefinement_aux_materialize O T b
    c.kind = .graphic v G ∧ DirectedGraphic c G := by
  have hh : ¬ starRefinement_aux_keep O b := by
    rintro ⟨a,_,rfl⟩
    cases e : a.kind <;> simp [starRefinement_aux_bag,e] at he
  dsimp only [starRefinement_aux_materialize]
  rw [starRefinement_aux_dataOf,dite_eq_right hh,he]
  exact ⟨rfl,hl,starRefinement_aux_circulations G⟩

private theorem starRefinement_aux_realizes (ho : O.Valid n false) (T : StarRefinement.SumTree)
    (hk : K.models) (hi : Function.Injective b.label)
    {H : Polyhedra.Digraph v b.edges} (he : b.rep = .cographic v H)
    (hd : H.Connected) (hl : StarRefinement.Loopless H) :
    (starRefinement_aux_core K).Realizes (starRefinement_aux_materialize O T b) := by
  obtain ⟨f,hf⟩ := starRefinement_aux_chosen hk
  obtain ⟨M,hm,loop,cls⟩ := hk.2.2.2.2.2.1
  have size := (core_min_edges hk.2.1 hk.2.2.1 hk.2.2.2.1).1
  obtain ⟨kind,dir,rep⟩ := starRefinement_aux_cographic ho T he hd hl
    ⟨H.tail (f ⟨0,by omega⟩)⟩ hm
  obtain ⟨q,surj,path,ends⟩ := starRefinement_aux_contract hk.2.2.1 hk.2.1 hk.2.2.2.1 hd
    (starRefinement_aux_corresponds hk hi he hf)
  refine ⟨v,H,M,f,q,kind,dir,rep,?_,?_,surj,path,ends⟩
  · exact fun i ↦ (starRefinement_aux_cls K hi i).symm ▸ loop i
  · intro i j
    change (starRefinement_aux_core K).cls (b.label i) = some j ↔ _
    erw [starRefinement_aux_cls K hi i,starRefinement_aux_classEq hf cls i j]
    tauto

end StarRealization

section StarSound

open Set
open private Site Site.tree Site.bags Site.piece Site.strong_middle Site.drawing drawAll_side
  Realizes.display Realizes.models Common
  from GroupOptimization.TU.StarRefinement

open private Site.tree Site.bags Site.piece Site.strong_middle Site.caps Site.route Site.index
  Site.labels Site.member Common.oldIds
  from GroupOptimization.TU.StarRefinement

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ} {b : StarRefinement.Bag}

private def starRefinement_aux_sound (O : SignedTree) (T : StarRefinement.SumTree) : Prop :=
  ∀ b ∈ T.bags, starRefinement_aux_keep O b ∨
    (∃ (v : ℕ) (G : Polyhedra.Digraph v b.edges), b.rep = .graphic v G) ∨
    (∃ (v : ℕ) (G : Polyhedra.Digraph v b.edges),
      b.rep = .cographic v G ∧ G.Connected ∧ StarRefinement.Loopless G ∧
        ∃ K : StarRefinement.Core b, K.models)

private theorem starRefinement_aux_original (O : SignedTree) :
    starRefinement_aux_sound O (starRefinement_aux_tree O) := by
  intro b hb
  exact .inl (List.mem_map.mp hb)

private theorem starRefinement_aux_noMatrix (h : starRefinement_aux_sound O T) :
    starRefinement_aux_known O T := by
  intro b hb r A he
  rcases h _ hb with old | ⟨v,G,e⟩ | ⟨v,G,e,_⟩
  · exact old
  · rw [he] at e; contradiction
  · rw [he] at e; contradiction

private theorem starRefinement_aux_simplifies (h : starRefinement_aux_sound O T)
    (ht : T.labelling n) : starRefinement_aux_simple O T := by
  intro b hb hn hc M hm
  rcases (h _ hb).resolve_left hn with ⟨v,G,e⟩|⟨v,G,e,hd,_,K,hk⟩
  · simp [StarRefinement.Bag.isCographic,e] at hc
  · exact starRefinement_aux_good hk (ht.1 b hb).1 e hd M hm

private theorem starRefinement_aux_connected (ho : O.Valid n false)
    (h : starRefinement_aux_sound O T) (hb : b ∈ T.bags) (hc : b.isCographic) :
    ∃ (v : ℕ) (G : Polyhedra.Digraph v b.edges),
      b.rep = .cographic v G ∧ G.Connected ∧ StarRefinement.Loopless G := by
  rcases h _ hb with ⟨a,ha,rfl⟩|⟨v,G,e⟩|⟨v,G,e,hd,hl,_⟩
  · obtain ⟨_,M,_,kind,_⟩ := ho.2.2 a ha
    unfold BagKind at kind
    cases he : a.kind with
    | cographic v G =>
      rw [he] at kind
      exact ⟨v,G,by simp [starRefinement_aux_bag,he],starRefinement_aux_conn kind.1.1,kind.1.2.1⟩
    | graphic | sporadic =>
      simp [starRefinement_aux_bag,he,StarRefinement.Bag.isCographic] at hc
  · simp [StarRefinement.Bag.isCographic,e] at hc
  · exact ⟨v,G,e,hd,hl⟩

private theorem starRefinement_aux_hasCore (ho : O.Valid n false) (h : starRefinement_aux_sound O T)
    (ht : T.labelling n) (hb : b ∈ T.bags) {K : StarRefinement.Core b} (hk : K.models) :
    (starRefinement_aux_core K).Realizes (starRefinement_aux_materialize O T b) := by
  obtain ⟨v,G,e,hd,hl⟩ := starRefinement_aux_connected ho h hb hk.1
  exact starRefinement_aux_realizes ho T hk (ht.1 _ hb).1 e hd hl

private theorem starRefinement_aux_site (h : starRefinement_aux_sound O T)
    (S : Site n (starRefinement_aux_tree O) T b) : starRefinement_aux_sound O (Site.tree S) := by
  intro c hc
  rcases ((Site.bags S) c).mp hc with ⟨p,hp,rfl⟩|⟨hc,_⟩
  · rcases List.mem_cons.mp hp with rfl|hp
    · obtain ⟨v,G,e,_⟩ := (Site.strong_middle S)
      exact .inr (.inl ⟨v,G,e⟩)
    · rw [show (Site.piece S) p = _ from drawAll_side (Site.route S) (Site.index S) (Site.caps S) (Site.labels S) (Site.member S) p hp]
      obtain ⟨v,G,e,hd,hs,_⟩ := Realizes.display ((Site.caps S) p hp)
      exact .inr (.inr ⟨v,G,e,hd,hs.1,_,Realizes.models ((Site.caps S) p hp)⟩)
  · exact h c hc

private theorem starRefinement_aux_singleEnd (O : SignedTree) (b : StarRefinement.Bag)
    (ht : T.topology) : starRefinement_aux_oneEnd O T.links [b.id] := by
  intro l hl _ e
  have eq := (List.mem_singleton.mp e.1).trans (List.mem_singleton.mp e.2).symm
  apply (ht.2.2.2.1 _ hl).2.2
  rw [eq]
  exact .refl _

private theorem starRefinement_aux_ids (O : SignedTree) :
    (starRefinement_aux_tree O).links.map StarRefinement.Link.id = O.links.map Link.id := by
  rw [starRefinement_aux_tree,List.map_map]; rfl

private theorem starRefinement_aux_inserted (c : Common n (starRefinement_aux_tree O) T)
    {as bs ls} (p : StarRefinement.Patch n T U as bs [] ls) :
    starRefinement_aux_fresh O ls := by
  obtain ⟨us,vs,ht,hu,pairs⟩ := p.2.2.2.1
  have hn := (hu.map StarRefinement.Link.id).nodup_iff.mp p.1.2.2.1
  rw [List.map_append] at hn
  intro l hl old
  rw [← starRefinement_aux_ids O] at old
  obtain ⟨k,hk,e⟩ := List.mem_map.mp ((Common.oldIds c) _ old)
  have mem : k ∈ us := ht.mem_iff.mp hk
  obtain ⟨j,hj,eq⟩ := (starRefinement_aux_mates pairs).1 k mem
  exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hl)
    (List.mem_map.mpr ⟨j,hj,eq.1.trans e⟩)

end StarSound

section StarSplit

open Set
open private Common
  from GroupOptimization.TU.StarRefinement

open private Common.labelling Common.topology
  from GroupOptimization.TU.StarRefinement

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ}
  {b m : StarRefinement.Bag} {K : StarRefinement.Core b}
  {A : Set (Fin K.verts)}

private theorem starRefinement_aux_projection (K : StarRefinement.Core b)
    (hi : Function.Injective b.label) {l : StarRefinement.Link} (h : l.labels ⊆ b.labels) :
    (starRefinement_aux_core K).projection (starRefinement_aux_back l) = K.projection l.labels := by
  ext j
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨i,rfl⟩ := h ha
    exact ⟨i,ha,(starRefinement_aux_cls K hi i).symm.trans he⟩
  · rintro ⟨i,hi',he⟩
    exact ⟨b.label i,hi',(starRefinement_aux_cls K hi i).trans he⟩

private theorem starRefinement_aux_subset (ht : T.labelling n) (hb : b ∈ T.bags)
    {l : StarRefinement.Link} (hl : l ∈ T.links) (hi : l.incident b.id) : l.labels ⊆ b.labels :=
  fun x hx ↦ (ht.2.2.2.2 b hb x (ht.2.2.2.1 l hl x hx)).mpr ⟨l,hl,hi,hx⟩

private theorem starRefinement_aux_caps {arm : StarRefinement.Arm} (ho : O.Valid n false)
    (su : starRefinement_aux_sound O U) (hu : U.labelling n)
    (hb : Function.Injective b.label) (ha : arm.bag ∈ U.bags) (hl : arm.link ∈ U.links)
    (hc : arm.caps K A m) :
    (starRefinement_aux_core K).Capped (starRefinement_aux_materialize O T b) A
      (starRefinement_aux_materialize O U m) (starRefinement_aux_materialize O U arm.bag)
      (starRefinement_aux_back arm.link) := by
  obtain ⟨h3,ends,L,hm,q,f,surj,paths,ran,eq,old,proj⟩ := hc
  have inc : arm.link.incident arm.bag.id ∧ arm.link.incident m.id := by
    unfold StarRefinement.Link.incident
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  have hi := (hu.1 _ ha).1
  refine ⟨h3,inc.2.imp Eq.symm Eq.symm,inc.1.imp Eq.symm Eq.symm,
    starRefinement_aux_core L,q,f,starRefinement_aux_hasCore ho su hu ha hm,surj,paths,ran,
    fun i ↦ Sym2.eq_iff.mpr (eq i),?_,?_⟩
  · rintro _ ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
    have e : arm.bag.label j = b.label i := hj
    have cl : (starRefinement_aux_core L).cls (b.label i) = L.cls j :=
      e ▸ starRefinement_aux_cls L hi j
    exact (congrArg (Option.map f) cl).trans
      ((old i j e.symm).trans (starRefinement_aux_cls K hb i).symm)
  · exact (congrArg (Set.image f) (starRefinement_aux_projection L hi
      (starRefinement_aux_subset hu ha hl inc.1))).trans proj

private theorem starRefinement_aux_middle (O : SignedTree) (U : StarRefinement.SumTree)
    {layers} (h : StarRefinement.Middle m layers) :
    Middle (starRefinement_aux_materialize O U m) (starRefinement_aux_back '' layers) := by
  obtain ⟨v,G,he,f,hg,tri,lab⟩ := h
  have size : v = 3 := by simpa using (Fintype.card_congr f).symm
  subst v
  have hl : StarRefinement.Loopless G := by
    intro i
    obtain ⟨j,hj,hj'⟩ := hg i
    rw [hj,hj']
    exact f.injective.ne (by omega)
  obtain ⟨kind,dir⟩ := starRefinement_aux_graphic O U he hl
  refine ⟨G,kind,dir,lab.trans ?_,?_⟩
  · ext x
    exact ⟨fun ⟨l,hl,hx⟩ ↦ ⟨_,⟨l,hl,rfl⟩,hx⟩,fun ⟨_,⟨l,hl,rfl⟩,hx⟩ ↦ ⟨l,hl,hx⟩⟩
  · rintro _ ⟨l,hl,rfl⟩
    exact tri l hl

private def starRefinement_aux_selected (T : StarRefinement.SumTree)
    (K : StarRefinement.Core b) (A : Set (Fin K.verts)) :=
  {l | l ∈ T.links ∧ l.incident b.id ∧ l.keys.length = 3 ∧
      K.projection l.labels = StarRefinement.cut K.graph A}

private theorem starRefinement_aux_selection (O : SignedTree) (ht : T.labelling n) (hb : b ∈ T.bags)
    (K : StarRefinement.Core b) (A : Set (Fin K.verts)) :
    {l | VirtualTriangle (starRefinement_aux_out O T) (starRefinement_aux_materialize O T b) l ∧
      (starRefinement_aux_core K).projection l = (starRefinement_aux_core K).cut A} =
    starRefinement_aux_back '' starRefinement_aux_selected T K A := by
  ext l
  constructor
  · rintro ⟨⟨hl,hi,h3⟩,e⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    have inc : k.incident b.id := hi.imp Eq.symm Eq.symm
    have eq := starRefinement_aux_projection K (ht.1 _ hb).1 (starRefinement_aux_subset ht hb hk inc)
    exact ⟨k,⟨hk,inc,h3,eq.symm.trans e⟩,rfl⟩
  · rintro ⟨k,⟨hk,hi,h3,e⟩,rfl⟩
    have eq := starRefinement_aux_projection K (ht.1 _ hb).1 (starRefinement_aux_subset ht hb hk hi)
    exact ⟨⟨List.mem_map_of_mem hk,hi.imp Eq.symm Eq.symm,h3⟩,eq.trans e⟩

private theorem starRefinement_aux_swap {X Y : SignedTree} {a c m d : Bag} {l k : Link}
    (h : Replacement n X Y [a] [m,c,d] [] [l,k]) : Replacement n X Y [a] [c,m,d] [] [l,k] := by
  obtain ⟨hy,tu,⟨keep,p,q⟩,links,bd,hz,hf⟩ := h
  have pm : [m,c,d].Perm [c,m,d] := List.Perm.swap _ _ _
  refine ⟨hy,fun b hb ↦ tu _ (pm.mem_iff.mpr hb),⟨keep,p,q.trans (pm.append_right _)⟩,?_,?_,?_,?_⟩
  · have mem (j) := (pm.map Bag.id).mem_iff (a := j)
    simpa only [mem] using links
  · exact bd.trans (by ext; simp only [exposed,mem_sdiff,mem_ofPred_eq,pm.mem_iff])
  · intro x
    rw [hz]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by simp only [pm.mem_iff]
  · intro x
    rw [hf]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by simp only [pm.mem_iff]

private theorem starRefinement_aux_splitCore (ho : O.Valid n false)
    (st : starRefinement_aux_sound O T) (su : starRefinement_aux_sound O U)
    (c : Common n (starRefinement_aux_tree O) T) (s : StarRefinement.Split n T U) :
    SplitCore n (starRefinement_aux_out O T) (starRefinement_aux_out O U) := by
  obtain ⟨b,m,arms,K,A,hk,sz,sel,mode,mid,p⟩ := s
  obtain ⟨keep,pt,pu⟩ := p.2.2.1
  have hb : b ∈ T.bags := pt.mem_iff.mpr (by simp)
  have core := starRefinement_aux_hasCore ho st (Common.labelling c) hb hk
  have rep := starRefinement_aux_patchLift (as := [b]) ho (Common.topology c) (Common.labelling c)
    (starRefinement_aux_noMatrix st) (starRefinement_aux_noMatrix su) (by simp [starRefinement_aux_fresh])
    (starRefinement_aux_inserted c p) (starRefinement_aux_singleEnd O b (Common.topology c)) p
  have caps (arm : StarRefinement.Arm) (ha : arm ∈ arms) {B} (h : arm.caps K B m) :=
    starRefinement_aux_caps (T := T) ho su p.2.1 ((Common.labelling c).1 _ hb).1
      (pu.mem_iff.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))))
      (show arm.link ∈ U.links by
        obtain ⟨_,_,_,q,_⟩ := p.2.2.2.1
        exact q.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem ha))) h
  have middle := starRefinement_aux_middle O U mid
  refine ⟨_,starRefinement_aux_materialize O U m,starRefinement_aux_core K,A,core,sz,?_⟩
  dsimp only
  erw [starRefinement_aux_selection O (Common.labelling c) hb K A]
  refine ⟨sel.image _,?_⟩
  rcases mode with ⟨hA,hB,a,d,rfl,ha,hd⟩|⟨hA,⟨l,hl,k,hk,ne⟩,d,rfl,hd⟩
  · refine Or.inl ⟨hA,hB,_,_,_,_,caps a (by simp) ha,caps d (by simp) hd,?_,
      starRefinement_aux_swap rep⟩
    have e : {l | l ∈ [a,d].map StarRefinement.Arm.link} = {a.link,d.link} := by ext; simp
    rw [e,Set.image_union,Set.image_pair] at middle
    exact middle
  · refine Or.inr ⟨hA,⟨_,⟨l,hl,rfl⟩,_,⟨k,hk,rfl⟩,fun e ↦ ne (congrArg Link.id e)⟩,
      _,_,caps d (by simp) hd,?_,rep⟩
    have e : {l | l ∈ [d].map StarRefinement.Arm.link} = {d.link} := by ext; simp
    rw [e,Set.image_union,Set.image_singleton,Set.union_singleton] at middle
    exact middle

end StarSplit

section StarRedraw

open private Common ActiveBag FinalDisplay GroupOptimization.StarRefinement.redraw redrawTree
  Frame.core Frame.models Frame.graph patch_redraw_at cographic_same_tensions core_min_edges
  from GroupOptimization.TU.StarRefinement

open private Common.labelling Common.topology ActiveBag.frame ActiveBag.marked FinalDisplay.graph
  FinalDisplay.sign FinalDisplay.connected FinalDisplay.integer FinalDisplay.binary
  FinalDisplay.physical FinalDisplay.simple
  from GroupOptimization.TU.StarRefinement

variable {O : SignedTree} {T : StarRefinement.SumTree} {n : ℕ} {b : StarRefinement.Bag}

private theorem starRefinement_aux_redrawCore (c : Common n (starRefinement_aux_tree O) T)
    (hb : b ∈ T.bags) (F : ActiveBag (starRefinement_aux_tree O) T b)
    (D : FinalDisplay (T := T) b) :
    ∃ L : StarRefinement.Core (GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)),
      L.models ∧ starRefinement_aux_core L = starRefinement_aux_core (Frame.core (ActiveBag.frame F)) := by
  let K := (Frame.core (ActiveBag.frame F))
  let d := GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)
  let L : StarRefinement.Core d := ⟨K.verts,K.edges,K.graph,K.cls,K.neg⟩
  have hk : K.models := (Frame.models (ActiveBag.frame F))
  obtain ⟨v,G,he,hd⟩ := (Frame.graph (ActiveBag.frame F))
  obtain ⟨M,hm,loop,cls⟩ := hk.2.2.2.2.2.1
  have size := (core_min_edges hk.2.1 hk.2.2.1 hk.2.2.2.1).1
  obtain ⟨i,_⟩ := hk.2.2.2.2.1 ⟨0,by omega⟩
  have rep : d.represents M := by
    refine ⟨hm.1,?_⟩
    change BinaryMatroids.Represents ((FinalDisplay.graph D).incidence.map (fun z ↦ (z : ℚ))) M.dual
    apply cographic_same_tensions (G.tail i) ((FinalDisplay.graph D).tail i) hd (FinalDisplay.connected D) hm.1
      (by simpa only [he] using hm.2) b.neg (FinalDisplay.sign D)
    intro y
    let x := Function.extend b.label y (fun _ ↦ 0)
    have hx (i) : x (b.label i) = y i := ((Common.labelling c).1 _ hb).1.extend_apply _ _ i
    simpa only [StarRefinement.Bag.allows,he,GroupOptimization.StarRefinement.redraw,hx]
      using! (FinalDisplay.integer D) x
  exact ⟨L,⟨rfl,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.1,⟨M,rep,loop,cls⟩,
    fun x ↦ ((FinalDisplay.integer D) x).symm.trans (hk.2.2.2.2.2.2 x)⟩,rfl⟩

private theorem starRefinement_aux_redraw (ho : O.Valid n false) (st : starRefinement_aux_sound O T)
    (c : Common n (starRefinement_aux_tree O) T) (hb : b ∈ T.bags)
    (F : ActiveBag (starRefinement_aux_tree O) T b) (D : FinalDisplay (T := T) b) :
    let U := redrawTree T b (GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D))
    starRefinement_aux_sound O U ∧
      RefinementStep n O (starRefinement_aux_out O T) (starRefinement_aux_out O U) := by
  let d := GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)
  let U := redrawTree T b d
  have phys (i) (hi : d.label i < n) : d.neg i = false := (FinalDisplay.physical D) i
    (fun l hm ↦ hi.not_ge ((Common.labelling c).2.2.2.1 l.val l.property.1 _ hm))
  obtain ⟨p,_,bags⟩ := patch_redraw_at hb (Common.topology c) (Common.labelling c) (c := d) rfl rfl
    ⟨((Common.labelling c).1 b hb).1,phys⟩ (FinalDisplay.integer D) (FinalDisplay.binary D)
  obtain ⟨L,hl,eq⟩ := starRefinement_aux_redrawCore c hb F D
  have su : starRefinement_aux_sound O U := by
    intro a ha
    rcases (bags a).mp ha with rfl|⟨ha,_⟩
    · exact .inr (.inr ⟨_,(FinalDisplay.graph D),rfl,(FinalDisplay.connected D),(FinalDisplay.simple D).1,L,hl⟩)
    · exact st _ ha
  have hp := starRefinement_aux_patchLift (as := [b]) ho (Common.topology c) (Common.labelling c) (starRefinement_aux_noMatrix st)
    (starRefinement_aux_noMatrix su) (by simp [starRefinement_aux_fresh])
    (by simp [starRefinement_aux_fresh]) (starRefinement_aux_singleEnd O b (Common.topology c)) p
  have old := starRefinement_aux_hasCore ho st (Common.labelling c) hb (Frame.models (ActiveBag.frame F))
  have new := starRefinement_aux_hasCore ho su p.2.1 ((bags d).mpr (.inl rfl)) hl
  rw [eq] at new
  refine ⟨su,.inr (.inr ⟨_,_,_,?_,old,new,hp⟩)⟩
  obtain ⟨_,l,hl,hi,h3⟩ := (ActiveBag.marked F)
  refine ⟨?_,starRefinement_aux_back l,List.mem_map_of_mem hl,hi.imp Eq.symm Eq.symm,h3⟩
  obtain ⟨v,G,he,hd,hg⟩ := starRefinement_aux_connected ho st hb (Frame.models (ActiveBag.frame F)).1
  obtain ⟨M,hm,_⟩ := (Frame.models (ActiveBag.frame F)).2.2.2.2.2.1
  obtain ⟨i,_⟩ := (Frame.models (ActiveBag.frame F)).2.2.2.2.1
    ⟨0,lt_of_lt_of_le (by decide : 0 < 6) (core_min_edges (Frame.models (ActiveBag.frame F)).2.1
      (Frame.models (ActiveBag.frame F)).2.2.1 (Frame.models (ActiveBag.frame F)).2.2.2.1).1⟩
  have kind := (starRefinement_aux_cographic ho T he hd hg ⟨G.tail i⟩ hm).1
  simp [Bag.cographic,kind]

end StarRedraw

section StarFusion

open Set
open private Common Fusion Matching Matching.out Adjacent Adjacent.incidents Adjacent.link
  Adjacent.cap Adjacent.ends spokeGraph spoke_loopless applyLayer_off applyLayer_on spoke_off spoke_on
  joined_link
  from GroupOptimization.TU.StarRefinement

open private Matching.nodes Matching.layer Matching.bits Matching.off Matching.oldKeys
  Matching.rim_external Matching.tail Fusion.cap Fusion.mid Fusion.tree Fusion.patch Fusion.G
  Fusion.matched Fusion.eps Fusion.out Fusion.v Fusion.link Fusion.fresh Fusion.adjacent Fusion.bare
  Fusion.midRep Fusion.loopless Fusion.tri Common.labelling Common.topology
  from GroupOptimization.TU.StarRefinement

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ}
  {b m : StarRefinement.Bag} {l : StarRefinement.Link}

private theorem starRefinement_aux_bare (ho : O.Valid n false)
    (st : starRefinement_aux_sound O T) (hb : b ∈ T.bags) (h : StarRefinement.BareK4 b l) :
    let a := starRefinement_aux_materialize O T b
    ∃ K : Polyhedra.Digraph 4 a.cols, a.kind = .cographic 4 K ∧ a.cols = 6 ∧
      DirectedCographic a K ∧ Function.Injective (fun i ↦ s(K.tail i,K.head i)) ∧
      Star K (a.label ⁻¹' l.labels) := by
  obtain ⟨_,G,he,rfl,size,simple,star⟩ := h
  obtain ⟨_,H,e,hd,_⟩ := starRefinement_aux_connected ho st hb
    (by simp [StarRefinement.Bag.isCographic,he])
  rw [he] at e
  obtain ⟨rfl,rfl⟩ := StarRefinement.Display.cographic.inj e
  obtain ⟨M,⟨hg,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (overQ G.incidence) univ
  have hm : b.represents M.dual := by
    refine ⟨hg,?_⟩
    rw [he,Matroid.dual_dual]
    exact hr
  obtain ⟨kind,dir,_⟩ := starRefinement_aux_cographic ho T he hd simple.1 ⟨0⟩ hm
  exact ⟨G,kind,size,dir,fun i j eq ↦ simple.2 _ _ (Sym2.eq_iff.mp eq),starRefinement_aux_coherent star⟩

private theorem starRefinement_aux_adjacentEnd (ht : T.topology) (J : Adjacent T b m l)
    (hf : l.id ∉ O.links.map Link.id) : starRefinement_aux_oneEnd O T.links [b.id,m.id] := by
  intro k hk old both
  have ne : l.id ≠ k.id := fun h ↦ hf (h.symm ▸ old)
  have path := joined_link (ls := T.links.filter fun j ↦ j.id != k.id)
    (l := l) (by simp [Adjacent.link J,ne])
  have bm : StarRefinement.joined (T.links.filter fun j ↦ j.id != k.id) b.id m.id := by
    rcases Adjacent.ends J with ⟨e,f⟩|⟨e,f⟩
    · rwa [e,f] at path
    · rw [e,f] at path
      exact .symm _ _ path
  apply (ht.2.2.2.1 k hk).2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at both
  rcases both with ⟨e|e,h|h⟩ <;> rw [e,h]
  · exact .refl _
  · exact bm
  · exact .symm _ _ bm
  · exact .refl _

private theorem starRefinement_aux_spokes {v w : ℕ} {H : Polyhedra.Digraph w b.edges}
    {G : Polyhedra.Digraph v m.edges} (D : Matching b m l H G) (eps : Bool) :
    let out := Matching.out D eps
    let W := spokeGraph G (Matching.nodes D) (Matching.layer D) ((Matching.bits D) eps)
    (∀ i, m.label i ∉ l.labels → ∃ j, out.label j = m.label i ∧
      W.tail j = (G.tail i).castSucc ∧ W.head j = (G.head i).castSucc) ∧
    ∀ i, m.label i ∈ l.labels → ∃ j, out.label j ∈ b.labels \ l.labels ∧
      s(W.tail j,W.head j) = s((G.tail i).castSucc,Fin.last v) := by
  dsimp only
  constructor
  · intro i hi
    have hh := (Matching.off D).mpr hi
    exact ⟨i,by simp only [Matching.out,applyLayer_off _ _ _ hh],
      spoke_off (G := G) (u := (Matching.nodes D)) (flip := (Matching.bits D) eps) hh⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (Matching.oldKeys D).symm.subset hi
    refine ⟨(Matching.layer D) j,?_,?_⟩
    · simp only [Matching.out,applyLayer_on]
      exact ⟨mem_range_self _,(Matching.rim_external D) j⟩
    · rw [(Matching.tail D),Sym2.eq_swap (a := ((Matching.nodes D) j).castSucc)]
      exact Sym2.eq_iff.mpr (spoke_on (G := G) (u := (Matching.nodes D)) (a := (Matching.layer D)) (flip := (Matching.bits D) eps) j)

private theorem starRefinement_aux_fusion (ho : O.Valid n false) (st : starRefinement_aux_sound O T)
    (c : Common n (starRefinement_aux_tree O) T) (F : Fusion n (starRefinement_aux_tree O) T) :
    starRefinement_aux_sound O (Fusion.tree F) ∧
      RefinementStep n O (starRefinement_aux_out O T) (starRefinement_aux_out O (Fusion.tree F)) := by
  have p := (Fusion.patch F) c
  let W := spokeGraph (Fusion.G F) (Matching.nodes (Fusion.matched F)) (Matching.layer (Fusion.matched F))
    (Matching.bits (Fusion.matched F) (Fusion.eps F))
  have e : (Fusion.out F).rep = .graphic ((Fusion.v F)+1) W := rfl
  have su : starRefinement_aux_sound O (Fusion.tree F) := by
    obtain ⟨keep,pt,pu⟩ := p.2.2.1
    intro x hx
    rcases List.mem_cons.mp (pu.mem_iff.mp hx) with rfl|hh
    · exact .inr (.inl ⟨_,W,e⟩)
    · exact st _ (pt.mem_iff.mpr (List.mem_append_right _ hh))
  have hf : (Fusion.link F).id ∉ O.links.map Link.id := by rw [← starRefinement_aux_ids O]; exact (Fusion.fresh F)
  have rep := starRefinement_aux_patchLift (as := [Fusion.cap F,Fusion.mid F]) ho (Common.topology c) (Common.labelling c) (starRefinement_aux_noMatrix st)
    (starRefinement_aux_noMatrix su) (by simpa [starRefinement_aux_fresh] using hf)
    (by simp [starRefinement_aux_fresh]) (starRefinement_aux_adjacentEnd (Common.topology c) (Fusion.adjacent F) hf) p
  obtain ⟨K,kind,size,dir,inj,star⟩ := starRefinement_aux_bare ho st (Adjacent.cap (Fusion.adjacent F)) (Fusion.bare F)
  obtain ⟨mg,md⟩ := starRefinement_aux_graphic O T (Fusion.midRep F) (Fusion.loopless F)
  obtain ⟨gg,gd⟩ := starRefinement_aux_graphic O (Fusion.tree F) e (spoke_loopless (Fusion.loopless F) _ _ _)
  have pair := Adjacent.incidents (Fusion.adjacent F)
  have spokes := starRefinement_aux_spokes (Fusion.matched F) (Fusion.eps F)
  exact ⟨su,.inr (.inl ⟨starRefinement_aux_materialize O T (Fusion.cap F),
    starRefinement_aux_materialize O T (Fusion.mid F),
    starRefinement_aux_materialize O (Fusion.tree F) (Fusion.out F),
    starRefinement_aux_back (Fusion.link F),Fusion.v F,K,Fusion.G F,W,
    kind,size,dir,inj,star,hf,pair.1.imp Eq.symm Eq.symm,pair.2.imp Eq.symm Eq.symm,
    mg,md,(Fusion.tri F).1,gg,gd,spokes.1,spokes.2,rep⟩)⟩

end StarFusion

section StarHistory

open private Site.split
  from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_history {n : ℕ} {S : SignedTree} (hs : S.Valid n false)
    {T : StarRefinement.SumTree}
    (events : Relation.ReflTransGen (starRefinement_aux_event n (starRefinement_aux_tree S))
      (starRefinement_aux_tree S) T) :
    starRefinement_aux_sound S T ∧
    Relation.ReflTransGen (RefinementStep n S) S (starRefinement_aux_out S T) := by
  induction events with
  | refl =>
    rw [starRefinement_aux_out_init hs.1]
    exact ⟨starRefinement_aux_original S,.refl⟩
  | @tail T U _ e ih =>
    obtain ⟨st,path⟩ := ih
    suffices ht : starRefinement_aux_sound S U ∧ RefinementStep n S
        (starRefinement_aux_out S T) (starRefinement_aux_out S U) from
      ⟨ht.1,path.tail ht.2⟩
    rcases e with ⟨c,⟨b,X,rfl⟩|⟨b,hb,⟨F⟩,D,rfl⟩|⟨F,rfl⟩⟩
    · have su := starRefinement_aux_site st X
      exact ⟨su,.inl (starRefinement_aux_splitCore hs st su c (Site.split X))⟩
    · exact starRefinement_aux_redraw hs st c hb F D
    · exact starRefinement_aux_fusion hs st c F

end StarHistory

/-- Lemma B.19 (Star refinement). For each separator D, both incident bags have size ≥ 2|D| + 1.
Cographic bags with virtual triangles have 3-connected simplifications on at least four elements.
Their virtual triangles carry (1,1,1). Refine such bags into cographic cores and graphic middle
bags so each cographic virtual triangle is a coherently directed star. Preserve all other bags,
properness, binary cycles and the integer kernel. Add at most 2t₀ bags and 12t₀ element occurrences.
With compact bag, link and virtual labels, time and register width are polynomial in `inputSize`. -/
theorem starRefinement :
    ∃ (q : Program) (d e : ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (S : SignedTree),
      S.Valid n false → S.RepresentsT T →
      let encode := S.compactEncoding n
      BitRun q d e (S.inputSize n) (encode S) fun out ↦
        ∃ U : SignedTree, out = encode U ∧ U.Valid n true ∧ U.RepresentsT T ∧
          Refines n S U := by
  obtain ⟨q,d,e,hq⟩ := starRefinement_aux_program
  refine ⟨q,d,e,?_⟩
  intro k n A S hs hr
  obtain ⟨t,y,run,calls,time,bits,T,rfl,proper,⟨seen,steps,events⟩,size⟩ := hq S hs
  suffices cert : (starRefinement_aux_out S T).Valid n true ∧
      Relation.ReflTransGen (RefinementStep n S) S (starRefinement_aux_out S T) by
    exact ⟨t,_,run,calls,time,bits,_,rfl,cert.1,(starRefinement_aux_preserves hs.1 hr cert.2).2,
      starRefinement_aux_refines hs.1 cert.2 size⟩
  obtain ⟨sound,path⟩ := starRefinement_aux_history hs events
  exact ⟨starRefinement_aux_valid hs proper steps (starRefinement_aux_simplifies sound proper.2.1),path⟩

end GroupOptimization.DeltaModularIP
end

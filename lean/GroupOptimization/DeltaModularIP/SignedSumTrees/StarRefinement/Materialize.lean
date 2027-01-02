import GroupOptimization.DeltaModularIP.SignedSumTrees.SignedFactorizationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section StarComposition

open Set

variable {R : Type} [CommRing R] {n : ℕ} {S U O : SignedTree}
  {old new kept : List Bag} {lost added : List Link}

def starRefinement_aux_link (l : Link) : StarRefinement.Link :=
  ⟨l.id, l.left, l.right, l.keys⟩

def starRefinement_aux_bag (b : Bag) : StarRefinement.Bag :=
  ⟨b.id,b.cols,(match b.kind with
    | .cographic v H => .cographic v H
    | _ => .matrix b.rows b.A),b.label,fun _ ↦ false⟩

def starRefinement_aux_tree (S : SignedTree) : StarRefinement.SumTree :=
  ⟨S.bags.map starRefinement_aux_bag, S.links.map starRefinement_aux_link⟩

private theorem starRefinement_aux_joined (ls : List Link) (a b : ℕ) :
    StarRefinement.joined (ls.map starRefinement_aux_link) a b ↔ joined ls a b := by
  unfold StarRefinement.joined joined
  simp only [List.mem_map,exists_exists_and_eq_and,starRefinement_aux_link]

theorem starRefinement_aux_topology (hs : S.Labelled n) :
    (starRefinement_aux_tree S).topology := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hs
  have hfilter (l : Link) :
      ((S.links.map starRefinement_aux_link).filter fun k ↦ k.id != l.id) =
        (S.links.filter fun k ↦ k.id != l.id).map starRefinement_aux_link := by
    rw [List.filter_map]
    rfl
  simp only [StarRefinement.SumTree.topology,starRefinement_aux_tree,List.map_map,
    show StarRefinement.Bag.id ∘ starRefinement_aux_bag = Bag.id from rfl,
    show StarRefinement.Link.id ∘ starRefinement_aux_link = Link.id from rfl]
  refine ⟨h₁,h₂,h₃,?_,fun a ha b hb ↦ (starRefinement_aux_joined _ _ _).mpr (h₄ a ha b hb)⟩
  intro j hj
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  obtain ⟨hl₁,hl₂,hnot⟩ := h₅ l hl
  refine ⟨hl₁,hl₂,?_⟩
  change ¬ StarRefinement.joined ((S.links.map starRefinement_aux_link).filter
    fun k ↦ k.id != l.id) l.left l.right
  rwa [hfilter, starRefinement_aux_joined]

private theorem starRefinement_aux_keys (ls : List Link) :
    (ls.map starRefinement_aux_link).flatMap StarRefinement.Link.keys = ls.flatMap Link.keys := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.flatMap_cons,ih]; rfl

theorem starRefinement_aux_labelling (hs : S.Labelled n) :
    (starRefinement_aux_tree S).labelling n := by
  obtain ⟨_,_,_,_,_,hinj,hu,hn,hv,hm⟩ := hs
  unfold StarRefinement.SumTree.labelling
  simp only [starRefinement_aux_tree,starRefinement_aux_keys]
  refine ⟨?_,?_,hn,?_,?_⟩
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact ⟨(hinj _ hb).1,fun _ _ ↦ rfl⟩
  · intro i
    obtain ⟨b,hb,hb'⟩ := hu i
    refine ⟨starRefinement_aux_bag b,⟨List.mem_map_of_mem hb.1,hb.2⟩,?_⟩
    rintro c ⟨hc,h⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact congrArg starRefinement_aux_bag (hb' d ⟨hd,h⟩)
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    exact hv l hl
  · intro c hc i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    refine (hm b hb i hi).trans ⟨?_,?_⟩
    · rintro ⟨l,hl,hb',hk⟩
      exact ⟨_,List.mem_map_of_mem hl,hb'.imp Eq.symm Eq.symm,hk⟩
    · rintro ⟨j,hj,hb',hk⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
      exact ⟨_,hl,hb'.imp Eq.symm Eq.symm,hk⟩

/-- Count one occurrence for each real element and two for each separator slot. -/
private theorem starRefinement_aux_occurrences (hs : S.Labelled n) :
    S.occurrences = n + 2 * (S.links.flatMap Link.keys).length := by
  have h := StarRefinement.occurrences_eq (starRefinement_aux_topology hs)
    (starRefinement_aux_labelling hs)
  simp only [StarRefinement.SumTree.occurrences,starRefinement_aux_tree,List.map_map,
    starRefinement_aux_keys] at h
  exact h

open private label_preimage_size from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_arity (hs : S.Labelled n) {b : Bag} {l : Link}
    (hb : b ∈ S.bags) (hl : l ∈ S.links) (hi : l.atBag b) :
    (b.label ⁻¹' l.D).ncard = l.keys.length :=
  label_preimage_size (starRefinement_aux_labelling hs)
    (b := starRefinement_aux_bag b) (l := starRefinement_aux_link l)
    (List.mem_map_of_mem hb) (List.mem_map_of_mem hl) (hi.imp Eq.symm Eq.symm)

private theorem starRefinement_aux_local (b : Bag) {x y : ℕ → R} (h : EqOn x y b.labels) :
    b.Allows x ↔ b.Allows y := by
  have he (i) : x (b.label i) = y (b.label i) := h ⟨i,rfl⟩
  simp only [Bag.Allows,he]

private theorem starRefinement_aux_owner {ls : List Link} {l k : Link} {a : ℕ}
    (hn : (ls.flatMap Link.keys).Nodup) (hl : l ∈ ls) (hk : k ∈ ls)
    (hal : a ∈ l.D) (hak : a ∈ k.D) : l = k := by
  induction ls with
  | nil => simp at hl
  | cons t ts ih =>
    obtain ⟨_,htail,hd⟩ := List.nodup_append'.mp hn
    rcases List.mem_cons.mp hl with h₁ | h₁ <;> rcases List.mem_cons.mp hk with h₂ | h₂
    · exact h₁.trans h₂.symm
    · subst l
      exact (hd hal (List.mem_flatMap.mpr ⟨_,h₂,hak⟩)).elim
    · subst k
      exact (hd hak (List.mem_flatMap.mpr ⟨_,h₁,hal⟩)).elim
    · exact ih htail h₁ h₂

private def starRefinement_aux_internal (bs : List Bag) (ls : List Link) : Prop :=
  ∀ l ∈ ls, l.left ∈ bs.map Bag.id ∧ l.right ∈ bs.map Bag.id

private theorem starRefinement_aux_sides {b c : Bag} {l : Link} {ids : List ℕ}
    (hb : l.atBag b) (hc : l.atBag c) (hbc : b.id ≠ c.id)
    (h : b.id ∈ ids) (k : c.id ∈ ids) : l.left ∈ ids ∧ l.right ∈ ids := by
  rcases hb with h₁ | h₁ <;> rcases hc with h₂ | h₂ <;> grind

/-- The glued coordinates that change in a replacement occur only on its internal links. -/
private theorem starRefinement_aux_glue (hs : S.bags.Perm (old ++ kept))
    (hu : U.bags.Perm (new ++ kept)) (hl : U.Labelled n)
    (ha : ∀ l ∈ added, l ∈ U.links) (hi : starRefinement_aux_internal new added)
    {D : Set ℕ} (hd : D = exposed new added)
    (htrace : ∀ x : ℕ → R, traceOn old D x → traceOn new D x)
    {z : Fin n → R} : S.Matched z → U.Matched z := by
  rintro ⟨x,hx,hbx⟩
  obtain ⟨y,hy,hby⟩ := htrace x ⟨x,fun _ _ ↦ rfl,fun b hb ↦
    hbx b (hs.mem_iff.mpr (List.mem_append_left _ hb))⟩
  let F := {a | ∃ l ∈ added, a ∈ l.D}
  let out (a : ℕ) := if a ∈ F then y a else x a
  obtain ⟨_,nd,_,_,_,_,_,hn,hv,hmem⟩ := hl
  refine ⟨out,?_,?_⟩
  · intro i
    have no : i.val ∉ F := by
      rintro ⟨l,h,k⟩
      exact i.isLt.not_ge (hv l (ha l h) _ k)
    simpa [out,no] using hx i
  intro b hb
  rcases List.mem_append.mp (hu.mem_iff.mp hb) with h | h
  · refine (starRefinement_aux_local b (x := y) ?_).mp (hby b h)
    intro a h'
    by_cases hF : a ∈ F
    · simp [out,hF]
    have hab : a ∈ D := hd ▸ ⟨⟨b,h,h'⟩,hF⟩
    simpa [out,hF] using hy hab
  refine (starRefinement_aux_local b (x := x) ?_).mp
    (hbx b (hs.mem_iff.mpr (List.mem_append_right _ h)))
  intro a h'
  have no : a ∉ F := by
    rintro ⟨l,hls,hk⟩
    have hU := ha l hls
    obtain ⟨e,he,hae,ha'⟩ := (hmem b hb a (hv l hU _ hk)).mp h'
    rw [starRefinement_aux_owner hn he hU ha' hk] at hae
    have nodup := (hu.map Bag.id).nodup_iff.mp nd
    rw [List.map_append] at nodup
    apply (List.nodup_append'.mp nodup).2.2 _ (List.mem_map_of_mem (f := Bag.id) h)
    rcases hae with r | r
    · exact r ▸ (hi l hls).1
    · exact r ▸ (hi l hls).2
  simp [out,no]

private theorem starRefinement_aux_patch (hs : S.Labelled n) (hp : Replacement n S U old new lost added)
    (hi : starRefinement_aux_internal old lost) (hj : starRefinement_aux_internal new added)
    (h : ∀ x : ℕ → R, traceOn old (exposed old lost) x ↔ traceOn new (exposed old lost) x)
    (z : Fin n → R) : S.Matched z ↔ U.Matched z := by
  obtain ⟨hu,_,⟨keep,hb,hc⟩,⟨ls,ks,hl,hk,_⟩,hd,_⟩ := hp
  exact ⟨starRefinement_aux_glue hb hc hu (fun l e ↦ hk.mem_iff.mpr (List.mem_append_left _ e))
      hj hd (fun x ↦ (h x).mp),
    starRefinement_aux_glue hc hb hs (fun l e ↦ hl.mem_iff.mpr (List.mem_append_left _ e))
      hi rfl (fun x ↦ (h x).mpr)⟩

private theorem starRefinement_aux_replace {k : ℕ} {T : Matrix (Fin k) (Fin n) ℤ}
    (hs : S.Labelled n) (ht : S.RepresentsT T) (hp : Replacement n S U old new lost added)
    (hi : starRefinement_aux_internal old lost) (hj : starRefinement_aux_internal new added) :
    U.Labelled n ∧ U.RepresentsT T := by
  obtain ⟨⟨M,hm,hc⟩,hz⟩ := ht
  exact ⟨hp.1,⟨M,hm,fun x ↦ (hc x).trans (starRefinement_aux_patch hs hp hi hj hp.2.2.2.2.2.2 _)⟩,
    fun x ↦ (hz x).trans (starRefinement_aux_patch hs hp hi hj hp.2.2.2.2.2.1 _)⟩

private theorem starRefinement_aux_distinct (hl : S.Labelled n) (hp : S.bags.Perm (old ++ kept)) :
    (old.map Bag.id).Nodup := by
  have h := (hp.map Bag.id).nodup_iff.mp hl.2.1
  rw [List.map_append] at h
  exact (List.nodup_append'.mp h).1

private theorem starRefinement_aux_step {k : ℕ} {T : Matrix (Fin k) (Fin n) ℤ}
    (hs : S.Labelled n) (ht : S.RepresentsT T) (h : RefinementStep n O S U) :
    U.Labelled n ∧ U.RepresentsT T := by
  rcases h with ⟨b,m,C,A,_,_,_,cases⟩ | h | ⟨b,c,C,_,_,_,hp⟩
  · rcases cases with ⟨_,_,c,d,l,j,hc,hd,_,hp⟩ | ⟨_,_,d,j,hd,_,hp⟩
    · obtain ⟨_,_,hu⟩ := hp.2.2.1
      have nd := starRefinement_aux_distinct hp.1 hu
      simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,not_or] at nd
      refine starRefinement_aux_replace hs ht hp (by simp [starRefinement_aux_internal]) ?_
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact starRefinement_aux_sides hc.2.2.1 hc.2.1 nd.1.1 (by simp) (by simp)
      · obtain rfl := List.mem_singleton.mp ha
        exact starRefinement_aux_sides hd.2.1 hd.2.2.1 nd.2.1 (by simp) (by simp)
    · obtain ⟨_,_,hu⟩ := hp.2.2.1
      have nd : m.id ≠ d.id := by simpa using starRefinement_aux_distinct hp.1 hu
      refine starRefinement_aux_replace hs ht hp (by simp [starRefinement_aux_internal]) ?_
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact starRefinement_aux_sides hd.2.1 hd.2.2.1 nd (by simp) (by simp)
  · obtain ⟨b,m,g,l,v,K,G,H,_,_,_,_,_,_,hb,hm,_,_,_,_,_,_,_,hp⟩ := h
    obtain ⟨_,hu,_⟩ := hp.2.2.1
    have nd : b.id ≠ m.id := by simpa using starRefinement_aux_distinct hs hu
    refine starRefinement_aux_replace hs ht hp ?_ (by simp [starRefinement_aux_internal])
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact starRefinement_aux_sides hb hm nd (by simp) (by simp)
  · exact starRefinement_aux_replace hs ht hp (by simp [starRefinement_aux_internal])
      (by simp [starRefinement_aux_internal])

/-- Every sequence of the allowed local moves preserves both matched kernels. -/
theorem starRefinement_aux_preserves {k : ℕ} {T : Matrix (Fin k) (Fin n) ℤ}
    (hs : S.Labelled n) (ht : S.RepresentsT T)
    (h : Relation.ReflTransGen (RefinementStep n O) S U) : U.Labelled n ∧ U.RepresentsT T := by
  induction h with
  | refl => exact ⟨hs,ht⟩
  | tail _ step ih => exact starRefinement_aux_step ih.1 ih.2 step

private theorem starRefinement_aux_account (hp : Replacement n S U old new lost added) :
    U.bags.length + old.length = S.bags.length + new.length ∧
    (U.links.flatMap Link.keys).length + (lost.flatMap Link.keys).length =
    (S.links.flatMap Link.keys).length + (added.flatMap Link.keys).length := by
  obtain ⟨_,_,⟨_,hT,hU⟩,⟨ls,ks,hl,hk,hpairs⟩,_⟩ := hp
  have he : ls.flatMap Link.keys = ks.flatMap Link.keys := by
    clear hl hk
    induction hpairs with
    | nil => rfl
    | cons hab _ ih => simp [hab.2.1,ih]
  have h₁ := hT.length_eq
  have h₂ := hU.length_eq
  have h₃ := (hl.flatMap_right Link.keys).length_eq
  have h₄ := (hk.flatMap_right Link.keys).length_eq
  simp only [List.length_append,List.flatMap_append,he] at h₁ h₂ h₃ h₄
  omega

private theorem starRefinement_aux_delta (hs : S.Labelled n) (h : RefinementStep n O S U) :
    U.Labelled n ∧ (U.links.flatMap Link.keys).length + 3 * S.bags.length =
      (S.links.flatMap Link.keys).length + 3 * U.bags.length := by
  rcases h with ⟨b,m,C,A,_,_,_,cases⟩ | h | ⟨b,c,C,_,_,_,hp⟩
  · rcases cases with ⟨_,_,c,d,l,j,hc,hd,_,hp⟩ | ⟨_,_,d,j,hd,_,hp⟩
    · refine ⟨hp.1,?_⟩
      obtain ⟨h₁,h₂⟩ := starRefinement_aux_account hp
      simp [-List.length_flatMap,hc.1,hd.1] at h₁ h₂
      omega
    · refine ⟨hp.1,?_⟩
      obtain ⟨h₁,h₂⟩ := starRefinement_aux_account hp
      simp [-List.length_flatMap,hd.1] at h₁ h₂
      omega
  · obtain ⟨b,m,g,l,v,K,G,H,_,_,_,_,star,_,hb,_,_,_,_,_,_,_,_,hp⟩ := h
    obtain ⟨_,hbag,_⟩ := hp.2.2.1
    obtain ⟨ls,_,hlink,_⟩ := hp.2.2.2.1
    have hl : l.keys.length = 3 := (starRefinement_aux_arity hs
      (hbag.mem_iff.mpr (by simp)) (hlink.mem_iff.mpr (by simp)) hb).symm.trans star.1
    refine ⟨hp.1,?_⟩
    obtain ⟨h₁,h₂⟩ := starRefinement_aux_account hp
    simp [-List.length_flatMap,hl] at h₁ h₂
    omega
  · refine ⟨hp.1,?_⟩
    obtain ⟨h₁,h₂⟩ := starRefinement_aux_account hp
    simp [-List.length_flatMap] at h₁ h₂
    omega

/-- Each net additional bag accounts for exactly one new triple at two ends. -/
private theorem starRefinement_aux_size (hs : S.Labelled n)
    (h : Relation.ReflTransGen (RefinementStep n O) S U) :
    U.Labelled n ∧ U.occurrences + 6 * S.bags.length = S.occurrences + 6 * U.bags.length := by
  induction h with
  | refl => exact ⟨hs,rfl⟩
  | tail _ step ih =>
    obtain ⟨hu,hd⟩ := starRefinement_aux_delta ih.1 step
    refine ⟨hu,?_⟩
    have he := ih.2
    rw [starRefinement_aux_occurrences ih.1] at he
    rw [starRefinement_aux_occurrences hu]
    omega

theorem starRefinement_aux_mates {α : Type} {P : α → α → Prop} {ls ks : List α}
    (h : List.Forall₂ P ls ks) :
    (∀ l ∈ ls, ∃ k ∈ ks, P l k) ∧ (∀ k ∈ ks, ∃ l ∈ ls, P l k) := by
  induction h with
  | nil => simp
  | @cons l k ls ks p _ ih =>
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact ⟨_,List.mem_cons_self,p⟩
      obtain ⟨i,hi,q⟩ := ih.1 _ h
      exact ⟨i,List.mem_cons_of_mem _ hi,q⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact ⟨_,List.mem_cons_self,p⟩
      obtain ⟨i,hi,q⟩ := ih.2 _ h
      exact ⟨i,List.mem_cons_of_mem _ hi,q⟩

private def starRefinement_aux_steady (O S : SignedTree) : Prop :=
  (∀ b ∈ O.bags, ¬ O.processed b → b ∈ S.bags ∧ ¬ S.processed b ∧
    ∀ l ∈ S.links, l.atBag b → l.id ∈ O.links.map Link.id) ∧
  (∀ l ∈ O.links, ∃ k ∈ S.links, k.id = l.id ∧ k.keys = l.keys)

private theorem starRefinement_aux_pass (st : starRefinement_aux_steady O S)
    (hp : Replacement n S U old new lost added)
    (hi : starRefinement_aux_internal new added)
    (hf : ∀ l ∈ lost, l.id ∉ O.links.map Link.id)
    (ho : ∀ b ∈ old, S.processed b ∨ ∃ l ∈ lost, l.atBag b) :
    starRefinement_aux_steady O U := by
  obtain ⟨hu,_,⟨keep,hb,hc⟩,⟨ls,ks,hl,hk,hpairs⟩,_⟩ := hp
  obtain ⟨left,right⟩ := starRefinement_aux_mates hpairs
  constructor
  · intro b hbo hn
    obtain ⟨hbs,ns,oldAt⟩ := st.1 b hbo hn
    have keepb : b ∈ keep := by
      apply (List.mem_append.mp (hb.mem_iff.mp hbs)).resolve_left
      intro h
      obtain ⟨l,hls,hat⟩ := (ho b h).resolve_left ns
      exact hf l hls (oldAt l (hl.mem_iff.mpr (List.mem_append_left _ hls)) hat)
    have notNew : b.id ∉ new.map Bag.id := by
      have nd := (hc.map Bag.id).nodup_iff.mp hu.2.1
      rw [List.map_append] at nd
      exact fun h ↦ (List.nodup_append'.mp nd).2.2 h (List.mem_map_of_mem keepb)
    have back (k) (h : k ∈ U.links) (he : k.atBag b) :
        ∃ l ∈ S.links, l.atBag b ∧ l.id = k.id ∧ l.keys = k.keys := by
      rcases List.mem_append.mp (hk.mem_iff.mp h) with h | h
      · obtain ⟨h₁,h₂⟩ := hi k h
        rcases he with h₃ | h₃
        · exact (notNew (h₃ ▸ h₁)).elim
        · exact (notNew (h₃ ▸ h₂)).elim
      obtain ⟨l,hls,hid,heq,ha,hz⟩ := right k h
      refine ⟨l,hl.mem_iff.mpr (List.mem_append_right _ hls),?_,hid,heq⟩
      rcases he with h₁ | h₁
      · split at ha
        · exact (notNew (h₁ ▸ ha)).elim
        · exact .inl (ha.trans h₁)
      · split at hz
        · exact (notNew (h₁ ▸ hz)).elim
        · exact .inr (hz.trans h₁)
    refine ⟨hc.mem_iff.mpr (List.mem_append_right _ keepb),?_,?_⟩
    · rintro ⟨hcog,k,hk',ha,ht⟩
      obtain ⟨l,hls,hat,_,heq⟩ := back k hk' ha
      exact ns ⟨hcog,l,hls,hat,by rwa [heq]⟩
    · intro k hku ha
      obtain ⟨l,hls,hat,hid,_⟩ := back k hku ha
      exact hid ▸ oldAt l hls hat
  · intro l h
    obtain ⟨k,hks,hid,hkeys⟩ := st.2 l h
    have hls := (List.mem_append.mp (hl.mem_iff.mp hks)).resolve_left
      (fun h' ↦ hf k h' (hid.symm ▸ List.mem_map_of_mem h))
    obtain ⟨j,hj,h₁,h₂,_⟩ := left k hls
    exact ⟨j,hk.mem_iff.mpr (List.mem_append_right _ hj),h₁.symm.trans hid,h₂.symm.trans hkeys⟩

private theorem starRefinement_aux_steady_step (st : starRefinement_aux_steady O S)
    (h : RefinementStep n O S U) : starRefinement_aux_steady O U := by
  rcases h with ⟨b,m,C,A,hb,_,sel,cases⟩ | h | ⟨b,c,C,hb,_,_,hp⟩
  · have mark : S.processed b := by
      obtain ⟨l,hl,_⟩ := sel
      obtain ⟨v,H,_,_,_,he,_⟩ := hb
      exact ⟨by simp [Bag.cographic,he],l,hl⟩
    rcases cases with ⟨_,_,c,d,l,j,hc,hd,_,hp⟩ | ⟨_,_,d,j,hd,_,hp⟩
    · obtain ⟨_,_,hu⟩ := hp.2.2.1
      have nd := starRefinement_aux_distinct hp.1 hu
      simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,not_or] at nd
      refine starRefinement_aux_pass st hp ?_ (by simp) (by simp [mark])
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact starRefinement_aux_sides hc.2.2.1 hc.2.1 nd.1.1 (by simp) (by simp)
      · obtain rfl := List.mem_singleton.mp ha
        exact starRefinement_aux_sides hd.2.1 hd.2.2.1 nd.2.1 (by simp) (by simp)
    · obtain ⟨_,_,hu⟩ := hp.2.2.1
      have nd : m.id ≠ d.id := by simpa using starRefinement_aux_distinct hp.1 hu
      refine starRefinement_aux_pass st hp ?_ (by simp) (by simp [mark])
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact starRefinement_aux_sides hd.2.1 hd.2.2.1 nd (by simp) (by simp)
  · obtain ⟨b,m,g,l,v,K,G,H,_,_,_,_,_,hf,hb,hm,_,_,_,_,_,_,_,hp⟩ := h
    exact starRefinement_aux_pass st hp (by simp [starRefinement_aux_internal])
      (by simpa only [List.forall_mem_singleton] using hf) (by simp [hb,hm])
  · exact starRefinement_aux_pass st hp (by simp [starRefinement_aux_internal])
      (by simp) (by simp [hb])

private theorem starRefinement_aux_steady_run
    (h : Relation.ReflTransGen (RefinementStep n O) O U) :
    starRefinement_aux_steady O U := by
  induction h with
  | refl => exact ⟨fun b hb hn ↦ ⟨hb,hn,fun _ hl _ ↦ List.mem_map_of_mem hl⟩,
      fun l hl ↦ ⟨l,hl,rfl,rfl⟩⟩
  | tail _ step ih => exact starRefinement_aux_steady_step ih step

theorem starRefinement_aux_refines (hs : S.Labelled n)
    (h : Relation.ReflTransGen (RefinementStep n S) S U)
    (hl : U.bags.length ≤ S.bags.length + 2 * S.t₀) :
    Refines n S U := by
  obtain ⟨fixed,links⟩ := starRefinement_aux_steady_run h
  have size := (starRefinement_aux_size hs h).2
  exact ⟨h,fun b hb hn ↦ (fixed b hb hn).1,links,hl,by omega⟩

end StarComposition

section StarInput

open Set StarRefinement.Canonical
open private cast_zero triangle_line from GroupOptimization.TU.LaminarTreeAlg
open private circulation triangle_flow from GroupOptimization.TU.StarRefinement

variable {n v r s m : ℕ} {S : SignedTree} {b : Bag} {l : Link} {M : Matroid (Fin b.cols)}

private theorem starRefinement_aux_indep (B : Matrix (Fin s) (Fin m) ℚ) (X : Set (Fin m)) :
    LinearIndepOn ℚ B.col X ↔ ∀ z ∈ LinearMap.ker B.mulVecLin,
      (∀ j ∉ X, z j = 0) → z = 0 := by
  classical
  have hsum (t : Finset (Fin m)) (z : Fin m → ℚ) (hz : ∀ j ∉ t, z j = 0) :
      ∑ j ∈ t, z j • B.col j = B.mulVecLin z := by
    change _ = B *ᵥ z
    rw [← B.vecMul_transpose, vecMul_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hz j hj]
  constructor
  · intro hi z hz hs
    have hs' : ∀ j ∉ X.toFinset, z j = 0 := by simpa using hs
    have ht : (X.toFinset : Set _) ⊆ X := by simp
    have hzero := linearIndepOn_iff'.mp hi X.toFinset z ht ((hsum _ _ hs').trans hz)
    exact funext fun j ↦ if hj : j ∈ X.toFinset then hzero j hj else hs' j hj
  · intro hn
    apply linearIndepOn_iff''.mpr
    intro t z ht hs hz j hj
    have hker : z ∈ LinearMap.ker B.mulVecLin := (hsum t z hs).symm.trans hz
    exact congrFun (hn z hker (fun k hk ↦ hs _ fun hkt ↦ hk (ht hkt))) j

private theorem starRefinement_aux_same (A : Matrix (Fin r) (Fin m) ℤ) (B : Matrix (Fin s) (Fin m) ℤ)
    (h : ∀ z, A *ᵥ z = 0 ↔ B *ᵥ z = 0) :
    LinearMap.ker (overQ A).mulVecLin = LinearMap.ker (overQ B).mulVecLin := by
  ext z
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  have hi (i) : ∃ t : ℤ, (t : ℚ) = (d.val : ℚ) * z i := by
    obtain ⟨t,ht⟩ := hd i
    exact ⟨t,by simpa [zsmul_eq_mul] using ht⟩
  choose x hx using hi
  have he : (Int.castRingHom ℚ ∘ x) = (d.val : ℚ) • z := funext hx
  have hn : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  have hs := ((cast_zero A x).trans (h x)).trans (cast_zero B x).symm
  rw [he,mulVec_smul,mulVec_smul,smul_eq_zero,smul_eq_zero,or_iff_right hn,or_iff_right hn] at hs
  exact hs

private theorem starRefinement_aux_dual {H : Polyhedra.Digraph v b.cols}
    (hm : ColumnMatroid b.A M) (hc : DirectedCographic b H) :
    BinaryMatroids.Represents (overQ H.incidence) M.dual := by
  obtain ⟨N,⟨hE,hn⟩,_⟩ := BinaryMatroids.exists_column_matroid (overQ H.incidence) univ
  obtain ⟨_,hr,ht⟩ := LaminarTrees.tension_spec H (M := N.dual)
    (by rw [Matroid.dual_dual]; exact ⟨hE,hn⟩)
  have eq := starRefinement_aux_same b.A (LaminarTrees.tensionBlock H).matrix fun z ↦
    (hc.2.2 z).trans (ht z).symm
  have hn' : ColumnMatroid b.A N.dual := by
    refine ⟨hr.1,fun X hx ↦ (hr.2 X hx).trans ?_⟩
    change LinearIndepOn ℚ (overQ (LaminarTrees.tensionBlock H).matrix).col X ↔ _
    rw [starRefinement_aux_indep,starRefinement_aux_indep,eq]
  have hMN := (BinaryMatroids.exists_column_matroid (overQ b.A) univ).unique
    (show M.E = univ ∧ BinaryMatroids.Represents (overQ b.A) M from hm) hn'
  rw [hMN,Matroid.dual_dual]
  exact hn

theorem starRefinement_aux_rep (htu : TU b.A) (hm : ColumnMatroid b.A M)
    (hg : BagKind S b M false) : (starRefinement_aux_bag b).represents M := by
  refine ⟨hm.1,?_⟩
  unfold BagKind at hg
  cases hk : b.kind with
  | cographic v H =>
    rw [hk] at hg
    simp only [starRefinement_aux_bag,hk]
    exact starRefinement_aux_dual hm hg.1
  | graphic | sporadic =>
    simp only [starRefinement_aux_bag,hk]
    exact ⟨_,b.A,htu,hm.2,fun _ ↦ Iff.rfl⟩

private theorem starRefinement_aux_end (hs : S.Labelled n)
    (hb : b ∈ S.bags) (hl : l ∈ S.links) (hi : l.atBag b) (hp : ProperAt b M l) :
    StarRefinement.ProperEnd (starRefinement_aux_bag b) M (starRefinement_aux_link l) := by
  have he := starRefinement_aux_arity hs hb hl hi
  obtain ⟨hD,hsize⟩ := hp
  unfold StarRefinement.ProperEnd
  simp only [starRefinement_aux_link,starRefinement_aux_bag,StarRefinement.Link.labels]
  rcases hD with h | ⟨f,h,_,hn⟩ | ⟨hc,ht⟩
  · rw [← he,h,ncard_empty] at hsize ⊢
    exact hsize
  · rw [← he,h,ncard_singleton] at hsize ⊢
    refine ⟨hsize,?_⟩
    intro i hi
    change i ∈ b.label ⁻¹' l.D at hi
    rw [h] at hi
    obtain rfl := mem_singleton_iff.mp hi
    exact hn
  · rw [← he,hc] at hsize ⊢
    exact ⟨hsize,ht⟩

private theorem starRefinement_aux_allows (hg : BagKind S b M false) (x : ℕ → ℤ) :
    (starRefinement_aux_bag b).allows x ↔ b.A *ᵥ (x ∘ b.label) = 0 := by
  unfold BagKind at hg
  cases hk : b.kind with
  | cographic v H =>
    rw [hk] at hg
    simp only [StarRefinement.Bag.allows,starRefinement_aux_bag,hk,StarRefinement.signed,
      Bool.false_eq_true,ite_false]
    exact (hg.1.2.2 _).symm
  | graphic | sporadic =>
    simp only [StarRefinement.Bag.allows,starRefinement_aux_bag,hk,StarRefinement.signed,
      Bool.false_eq_true,ite_false,Int.cast_id]
    constructor
    · rintro ⟨z,hz,he⟩
      rwa [show x ∘ b.label = z from (funext he).symm]
    · exact fun hz ↦ ⟨_,hz,fun _ ↦ rfl⟩

theorem starRefinement_aux_circulations (G : Polyhedra.Digraph v m) :
    BagModel.Circulations G.incidence G := by
  intro x
  have eq : G.incidence *ᵥ x = -G.outflow x := by
    funext i
    rw [Matrix.mulVec]
    simp [ArcEndpoints.outflow, GroupConstrainedIP.contribution, Polyhedra.Digraph.incidence,
      dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [eq, neg_eq_zero]

private theorem starRefinement_aux_positive (hg : BagKind S b M false)
    (ht : VirtualTriangle S b l) :
    b.A *ᵥ (b.label ⁻¹' l.D).indicator (fun _ ↦ (1 : ℤ)) = 0 := by
  unfold BagKind at hg
  cases hk : b.kind with
  | cographic v H =>
    rw [hk] at hg
    exact (hg.2 l ht).2.1
  | graphic v G =>
    rw [hk] at hg
    apply (hg.1.2 _).mpr
    apply (starRefinement_aux_circulations G _).mp
    have h := (triangle_flow (hg.2 l ht) ((b.label ⁻¹' l.D).indicator (fun _ ↦ (1 : ℤ)))
      (fun _ hi ↦ indicator_of_notMem hi _)).mpr ⟨1,fun _ hi ↦ indicator_of_mem hi _⟩
    simpa [circulation] using h
  | sporadic f =>
    rw [hk] at hg
    have he := hg.2.2 l ht.1 ht.2.1
    rw [ht.2.2] at he
    contradiction

private theorem starRefinement_aux_line (hs : S.Valid n false) (hb : b ∈ S.bags)
    (ht : VirtualTriangle S b l) (x : ℕ → ℤ) (hx : ∀ a ∉ l.D, x a = 0) :
    (starRefinement_aux_bag b).allows x ↔ ∀ i ∈ l.D, ∀ j ∈ l.D, x i = x j := by
  obtain ⟨_,N,hm,hg,hp⟩ := hs.2.2 b hb
  have hcard := (starRefinement_aux_arity hs.1 hb ht.1 ht.2.1).trans ht.2.2
  have hc : N.IsCircuit (b.label ⁻¹' l.D) := by
    rcases (hp l ht.1 ht.2.1).1 with h | ⟨f,h,_⟩ | h
    · simp [h] at hcard
    · simp [h] at hcard
    · exact h.2.1
  rw [starRefinement_aux_allows hg,triangle_line (x := x ∘ b.label) hm hc (starRefinement_aux_positive hg ht)
    (fun i hi ↦ hx (b.label i) hi)]
  have hsub : l.D ⊆ range b.label := by
    obtain ⟨_,_,_,_,_,_,_,_,hv,hl⟩ := hs.1
    exact fun i hi ↦ (hl b hb _ (hv l ht.1 i hi)).mpr ⟨l,ht.1,ht.2.1,hi⟩
  constructor
  · intro h i hi j hj
    obtain ⟨a,rfl⟩ := hsub hi
    obtain ⟨d,rfl⟩ := hsub hj
    exact h a hi d hj
  · exact fun h i hi j hj ↦ h _ hi _ hj

theorem starRefinement_aux_proper (hs : S.Valid n false) :
    (starRefinement_aux_tree S).proper n := by
  refine ⟨starRefinement_aux_topology hs.1,starRefinement_aux_labelling hs.1,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hu,N,hm,hg,hp⟩ := hs.2.2 a ha
    refine ⟨N,starRefinement_aux_rep hu hm hg,?_⟩
    intro j hj h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    have he : l.atBag a := h.imp Eq.symm Eq.symm
    exact starRefinement_aux_end hs.1 ha hl he (hp _ hl he)
  · intro j hj ha c hc hl d hd hr
    obtain ⟨l,hL,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,hA,rfl⟩ := List.mem_map.mp hc
    obtain ⟨b,hB,rfl⟩ := List.mem_map.mp hd
    intro x hx
    exact (starRefinement_aux_line (l := l) hs hA ⟨hL,.inl hl.symm,ha⟩ x hx).trans
      (starRefinement_aux_line (l := l) hs hB ⟨hL,.inr hr.symm,ha⟩ x hx).symm

theorem starRefinement_aux_conn {G : Polyhedra.Digraph v m}
    (h : ArcEndpoints.Connected G) : Polyhedra.Digraph.Connected G := by
  intro u w
  obtain ⟨p⟩ := h.preconnected u w
  induction p with
  | nil => exact .refl _
  | cons he _ ih =>
    refine .trans _ _ _ ?_ ih
    rcases he.2 with ⟨i,hi,hj⟩ | ⟨i,hi,hj⟩
    · exact .rel _ _ ⟨i,mem_univ _,hi,hj⟩
    · exact .symm _ _ (.rel _ _ ⟨i,mem_univ _,hi,hj⟩)

private theorem starRefinement_aux_promise (hs : S.Valid n false) :
    (starRefinement_aux_tree S).inputPromise := by
  intro c hc h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hcog,j,hj,he,h3⟩ := h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  obtain ⟨ht,N,hm,hg,_⟩ := hs.2.2 a ha
  have hr := starRefinement_aux_rep ht hm hg
  unfold BagKind at hg
  cases hk : a.kind with
  | cographic v H =>
    rw [hk] at hg
    obtain ⟨J,hJ,hn,hp,hsz,hc⟩ := (hg.2 l ⟨hl,he.imp Eq.symm Eq.symm,h3⟩).1
    refine ⟨v,H,by simp [starRefinement_aux_bag,hk],starRefinement_aux_conn hg.1.1,hg.1.2.1,N,hr,J,hJ,hsz,hc,hn,hp⟩
  | graphic | sporadic =>
    simp [StarRefinement.Bag.isCographic,starRefinement_aux_bag,hk] at hcog

end StarInput

section StarEvents

open StarRefinement StarRefinement.Calc
open private Site Site.tree Site.decreases Site.split Site.common Fusion Fusion.tree Fusion.common
  Fusion.absorb Fusion.decreases ActiveBag Common FinalDisplay GroupOptimization.StarRefinement.redraw
  redrawTree mapBags pending pending_bound Scene Scene.action Scene.advance Scene.archive
  Scene.activeN Scene.activeTest Scene.smallTest Scene.selectedCut Scene.selectedJoin Scene.Shows
  Scene.Shows.chooseActive Scene.Shows.chooseFusion SplitData.Input SplitData.Input.ports
  JoinData.Input CutPlan.site Ports.Presents.plan Ports.Presents.ready RunState Trace Trace.snoc
  weight remaining credit desk GroupOptimization.StarRefinement.Calc.advance orbitRaw orbit_clip
  ClipOf.active ClipOf.unpack wordPalette rawInput WordsFit palette_numbers route_space archive_room
  occurrences_fit active_pos split_credit splitScene_spec splitScene split_active_bound split_growth
  split_advance split_words split_potential displayScene_spec displayScene display_active_lt
  display_advance display_potential pending_redraw redraw_words joinedScene_spec joinedScene
  joined_active_zero join_advance joined_words fusion_potential start_run active_bound
  GroupOptimization.StarRefinement.Calc.start Vec.Shows.room Vec.Shows.length Vec.len Ports.bad
  SplitData.ports Frame.core Frame.models Scene.bags Scene.Shows.bags ActiveBag.frame Common.topology
  Common.labelling Common.arity Common.oldIds FinalDisplay.graph FinalDisplay.sign RunState.mk
  RunState.route RunState.common RunState.showTree RunState.words RunState.budget
  from GroupOptimization.TU.StarRefinement

local notation "eventState" => orbitRaw wordPalette GroupOptimization.StarRefinement.Calc.start GroupOptimization.StarRefinement.Calc.advance

def starRefinement_aux_event (n : ℕ) (O T U : StarRefinement.SumTree) : Prop :=
  Common n O T ∧ ((∃ b, ∃ S : Site n O T b, U = (Site.tree S)) ∨
    (∃ b ∈ T.bags, Nonempty (ActiveBag O T b) ∧
      ∃ D : FinalDisplay (T := T) b, U = redrawTree T b (GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D))) ∨
    (∃ F : Fusion n O T, U = (Fusion.tree F)))

private def starRefinement_aux_progress (k : ℕ) (O : StarRefinement.SumTree) (xs : List StarRefinement.SumTree)
    (T : StarRefinement.SumTree) (s : ℕ) : Prop :=
  ∃ U t, starRefinement_aux_event k O T U ∧ RunState k O (xs++[U]) U t ∧
    weight k O (xs++[U]) U t < weight k O xs T s

private theorem starRefinement_aux_commit_step {k O xs T s} {S : Scene table} {U t} (ho : O.proper k)
    (rt : Playback.Route k O (xs++[U]) U t) (C : Common k O U)
    (eq : GroupOptimization.StarRefinement.Calc.advance.get (eventState (O.encode k) xs.length) = (Scene.archive S).get (eventState (O.encode k) xs.length))
    (shown : (Scene.Shows S) (eventState (O.encode k) xs.length) k O U)
    (fits : WordsFit (wordPalette.get (rawInput (O.encode k))) (U.encode k))
    (bud : credit O U t ((Scene.activeN S) (eventState (O.encode k) xs.length)))
    (dec : remaining O U t ((Scene.activeN S) (eventState (O.encode k) xs.length)) < weight k O xs T s) :
    (starRefinement_aux_event k O T U) → starRefinement_aux_progress k O xs T s := by
  intro evt
  have space := route_space rt ho.1 ho.2.1 bud.1
  have clip := orbit_clip wordPalette GroupOptimization.StarRefinement.Calc.start GroupOptimization.StarRefinement.Calc.advance (O.encode k) xs.length S eq
  have pn := palette_numbers (O.encode k)
  have hs : (Scene.Shows desk) (eventState (O.encode k) (xs.length+1)) k O U := (ClipOf.unpack clip) pn shown fits space
  have hc : (Scene.activeN desk) (eventState (O.encode k) (xs.length+1)) = (Scene.activeN S) (eventState (O.encode k) xs.length) :=
    (ClipOf.active clip) pn shown fits space
  have len : (xs++[U]).length = xs.length+1 := by simp
  refine ⟨U,t,evt,RunState.mk rt C ?_ fits ?_,?_⟩
  · rw [len]; exact hs
  · rw [len,hc]; exact bud
  · unfold weight; rw [len,hc]; exact dec

private def starRefinement_aux_NextScene {k : ℕ} {O : StarRefinement.SumTree} {xs : List StarRefinement.SumTree} {T : StarRefinement.SumTree} {s : ℕ} (L : Scene table) (y : table.carrier (Query.span (O.encode k))) :=
  ∃ (U : StarRefinement.SumTree) (t : ℕ) (Z : Scene table), starRefinement_aux_event k O T U ∧ Playback.Route k O (xs++[U]) U t ∧ Common k O U ∧ (Scene.advance L).get y = (Scene.archive Z).get y ∧
    (Scene.Shows Z) y k O U ∧ WordsFit (wordPalette.get (rawInput (O.encode k))) (U.encode k) ∧ credit O U t ((Scene.activeN Z) y) ∧
    remaining O U t ((Scene.activeN Z) y) < remaining O T s ((Scene.activeN L) y)

set_option maxHeartbeats 1200000 in
private theorem starRefinement_aux_next_scene {k : ℕ} {O T : StarRefinement.SumTree} {xs : List StarRefinement.SumTree} {s : ℕ} {L : Scene table} {y : table.carrier (Query.span (O.encode k))}
    (route : Playback.Route k O xs T s) (sc : (Scene.Shows L) y k O T) (C : Common k O T) (ho : O.proper k)
    (words : WordsFit (wordPalette.get (rawInput (O.encode k))) (T.encode k))
    (budget : credit O T s ((Scene.activeN L) y)) (act : (Scene.action L).get y) :
    starRefinement_aux_NextScene (k := k) (O := O) (xs := xs) (s := s) (T := T) L y := by
  classical
  let input := O.encode k
  have pn := palette_numbers input
  have source := route_space route ho.1 ho.2.1 budget.1
  have source' : (T.encode k).length < Query.span input := (archive_room source).1
  have width : (Vec.len (Scene.bags L)).get y ≤ Query.span input := (Vec.Shows.length (Scene.Shows.bags sc)).trans_le (Vec.Shows.room (Scene.Shows.bags sc)).le
  by_cases active : (any (Scene.activeTest L)).get y
  · obtain ⟨i,F,on,name,hJ⟩ := (Scene.Shows.chooseActive sc) active (occurrences_fit source')
    let b := T.bags[i.val]
    have hb : b ∈ T.bags := List.getElem_mem ..
    have J : SplitData.Input (Scene.selectedCut L) y k T (Frame.core (ActiveBag.frame F)) := hJ
    have pos := (active_pos L y width).mp active
    have pi := budget.2 pos
    by_cases bad : (any (Ports.bad (SplitData.ports (Scene.selectedCut L)))).get y
    · obtain ⟨P,two,shore⟩ := Ports.Presents.plan (ActiveBag.frame F) (SplitData.Input.ports J) (Common.topology C) bad
      let S := CutPlan.site (ActiveBag.frame F) P hb (Common.topology C) (Common.labelling C) (Common.arity C)
      have drop := (Site.decreases S) (Common.oldIds C)
      have rt := route.split (Site.split S)
      obtain ⟨lim,bank⟩ := split_credit pi drop
      have space := route_space rt ho.1 ho.2.1 lim
      have size : ((Site.tree S).encode k).length < Query.span input := (archive_room space).1
      have shown := splitScene_spec (B := (ActiveBag.frame F)) (J := (Scene.selectedCut L)) sc J P hb C two shore size
      have a := split_active_bound sc (Scene.selectedCut L) shown (archive_room space).2
      have g := split_growth (Site.split S)
      refine ⟨(Site.tree S),s+1,splitScene L (Scene.selectedCut L),⟨C,.inl ⟨b,S,rfl⟩⟩,rt,(Site.common S) C,split_advance L active bad,shown,
        split_words pn S words source size,?_,?_⟩
      · exact ⟨lim,fun _ ↦ bank⟩
      · exact split_potential lim a g
    · have ready := Ports.Presents.ready (SplitData.Input.ports J) (Frame.models (ActiveBag.frame F)) bad
      obtain ⟨D,step,common,shown⟩ := displayScene_spec (F := F) (J := (Scene.selectedCut L)) sc J hb C ready
      let c := GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)
      let U := redrawTree T b c
      have a := display_active_lt sc (Scene.selectedCut L) i name on
      have len : U.bags.length = T.bags.length := by simp [U,redrawTree,mapBags]
      have co : b.isCographic = c.isCographic := (Frame.models (ActiveBag.frame F)).1
      have inc : (pending O U).ncard ≤ (pending O T).ncard :=
        Set.ncard_le_ncard (pending_redraw (b := b) (c := c) rfl co)
          (Set.Finite.subset (Finset.finite_toSet _) (pending_bound O T (Common.topology C)).1)
      refine ⟨U,s,displayScene L (Scene.selectedCut L),⟨C,.inr (.inl ⟨b,hb,⟨F⟩,D,rfl⟩)⟩,route.display step,common,display_advance L active bad,shown,
        redraw_words pn C F hb D words source',?_,?_⟩
      · exact ⟨budget.1,fun _ ↦ (Nat.add_le_add_left inc s).trans pi⟩
      · exact display_potential (v := 6*(O.triangleIncidences-s)) a len
  · have small : (any (Scene.smallTest L)).get y := act.resolve_left active
    have zero : (Scene.activeN L) y = 0 := Nat.eq_zero_of_not_pos (mt (active_pos L y width).mpr active)
    obtain ⟨F,hJ⟩ := (Scene.Shows.chooseFusion sc) small C
    have J : JoinData.Input (Scene.selectedJoin L) y F := hJ
    have rt := route.absorb ((Fusion.absorb F) C)
    have space := route_space rt ho.1 ho.2.1 budget.1
    have size : ((Fusion.tree F).encode k).length < Query.span input := (archive_room space).1
    have shown := joinedScene_spec sc J C size
    have zero' := joined_active_zero sc (Scene.selectedJoin L) J C size zero
    have less := (Fusion.decreases F) C
    refine ⟨(Fusion.tree F),s,joinedScene L (Scene.selectedJoin L),⟨C,.inr (.inr ⟨F,rfl⟩)⟩,rt,(Fusion.common F) C,join_advance L active small,shown,
      joined_words pn C F words size,?_,?_⟩
    · exact ⟨budget.1,fun pos ↦ (Nat.lt_irrefl 0 (pos.trans_eq zero')).elim⟩
    · exact fusion_potential (v := 6*(O.triangleIncidences-s)) zero zero' less

private theorem starRefinement_aux_run_progress {k O xs T s} (h : RunState k O xs T s) (ho : O.proper k)
    (act : (Scene.action desk).get (eventState (O.encode k) xs.length)) : starRefinement_aux_progress k O xs T s := by
  obtain ⟨U,t,Z,evt,rt,C,eq,shown,w,bud,dec⟩ := starRefinement_aux_next_scene (RunState.route h) (RunState.showTree h) (RunState.common h) ho (RunState.words h) (RunState.budget h) act
  exact starRefinement_aux_commit_step (T := T) (s := s) (S := Z) ho rt C eq shown w bud dec evt

private theorem starRefinement_aux_finish_run {k O xs T s D} (ho : O.proper k) (h : RunState k O xs T s) (trace : Trace k O xs)
    (events : Relation.ReflTransGen (starRefinement_aux_event k O) O T)
    (bound : xs.length+weight k O xs T s ≤ D) :
    ∃ ys U t, Relation.ReflTransGen (starRefinement_aux_event k O) O U ∧ RunState k O ys U t ∧ Trace k O ys ∧ ¬ (Scene.action desk).get (eventState (O.encode k) ys.length) ∧ ys.length ≤ D := by
  by_cases go : (Scene.action desk).get (eventState (O.encode k) xs.length)
  · obtain ⟨U,t,evt,next,lt⟩ := starRefinement_aux_run_progress h ho go
    apply starRefinement_aux_finish_run ho next ((Trace.snoc trace) go (RunState.showTree next)) (events.tail evt)
    simp only [List.length_append,List.length_singleton]; omega
  · exact ⟨xs,T,s,events,h,trace,go,(Nat.le_add_right ..).trans bound⟩
termination_by weight k O xs T s

private theorem starRefinement_aux_bounded_run {k O} (hp : O.proper k) (hi : O.inputPromise) :
    ∃ xs T s, Relation.ReflTransGen (starRefinement_aux_event k O) O T ∧ RunState k O xs T s ∧ Trace k O xs ∧ ¬ (Scene.action desk).get (eventState (O.encode k) xs.length) ∧
      xs.length ≤ 6*O.triangleIncidences+2*O.bags.length := by
  let h := start_run hp hi
  have a := active_bound (RunState.showTree h)
  apply starRefinement_aux_finish_run hp h (fun i ↦ Fin.elim0 i) .refl
  change 0+(6*(O.triangleIncidences-0)+_+O.bags.length) ≤ _
  omega

end StarEvents

section StarRoute

open LaminarTrees.Star
open IntegerTape StarRefinement LaminarTrees.Embed
open StarRefinement.Playback
open private GroupOptimization.StarRefinement.Query.limit GroupOptimization.StarRefinement.Query.uniform_columns
  GroupOptimization.StarRefinement.Calc.wordPalette GroupOptimization.StarRefinement.Calc.rawRead GroupOptimization.StarRefinement.Calc.rawRead_spec
  GroupOptimization.StarRefinement.Calc.rawInput GroupOptimization.StarRefinement.Calc.WordsFit GroupOptimization.StarRefinement.Calc.bounded_run
  GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.column GroupOptimization.StarRefinement.Calc.tagColumn GroupOptimization.StarRefinement.Calc.valColumn
  GroupOptimization.StarRefinement.Calc.final_at_rest GroupOptimization.StarRefinement.Calc.commands_spec GroupOptimization.StarRefinement.Calc.route_zero
  GroupOptimization.StarRefinement.Calc.Vec.Shows.room GroupOptimization.StarRefinement.Calc.code_at GroupOptimization.StarRefinement.Playback.fits_mono from GroupOptimization.TU.StarRefinement

/-- Apply the bond-splitting and absorption algorithm to the graph and matrix displays.
The bound includes the checkpoint records for the successive replacements. -/
private theorem starRefinement_aux_route :
    ∃ (p : IntegerTape.Program) (C d : ℕ), IntegerTape.OracleFree p ∧
      ∀ (n : ℕ) (S : SignedTree), S.Valid n false →
      let T := starRefinement_aux_tree S
      let bound := C * (1 + RationalTape.entriesSize (T.encode n))^d
      ∃ t y U, Executes p (refineStart n T) t y ∧ Within (refineStart n T) t bound bound ∧
        y.result = ([], StarRefinement.SumTree.encode U n) ∧ U.proper n ∧
        StarRefinement.Refinement n T U (StarRefinement.Checkpoint n p (refineStart n T) t) ∧
        Relation.ReflTransGen (starRefinement_aux_event n T) T U ∧
        Range (T.encode n) (U.encode n) := by
  obtain ⟨g,C,d,hg,go⟩ := GroupOptimization.StarRefinement.Query.uniform_columns _ _
    (GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.tagColumn)
    (GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.valColumn)
  refine ⟨g.seq program,17*C+4,d,⟨hg,oracleFree⟩,?_⟩
  intro n S hs
  let T := starRefinement_aux_tree S
  have hd : T.proper n := starRefinement_aux_proper hs
  have hi := starRefinement_aux_promise hs
  obtain ⟨trees,U,s,events,h,trace,halt,time⟩ := starRefinement_aux_bounded_run hd hi
  have read := GroupOptimization.StarRefinement.Calc.commands_spec hd h trace halt time
  obtain ⟨route,common,shows,words,budget⟩ := h
  obtain ⟨proper,stars⟩ := GroupOptimization.StarRefinement.Calc.final_at_rest shows common halt
  have unchanged (z : T.triangleIncidences=0) : U=T :=
    GroupOptimization.StarRefinement.Calc.route_zero route z (Nat.eq_zero_of_le_zero (budget.1.trans_eq z))
  have room := GroupOptimization.StarRefinement.Calc.Vec.Shows.room read
  have range : Range (T.encode n) (U.encode n) := by
    apply copied words
    have len := room
    simp only [script,List.length_map,List.length_append] at len
    omega
  obtain ⟨t,z,ex,bd,bs,p1,p2,p3,z4,z5,ht,ho,arr⟩ := go (T.encode n)
  have loaded : Loaded z (script n trees U) := by
    refine ⟨⟨z4,z5,?_⟩,p3,ht,ho⟩
    intro j hj
    obtain ⟨op,arg⟩ := arr j (lt_of_le_of_lt hj room)
    obtain ⟨oc,ac⟩ := GroupOptimization.StarRefinement.Calc.code_at read j
    simpa [p1,p2] using And.intro (op.trans oc) (fun h ↦ arg.trans (ac h))
  obtain ⟨t',z',j,rc,bc,out,hist⟩ := compile_route route ex bd loaded
    (by intro i; change ((refineStart n T).rat 0).cell i.val = _; simp [refineStart,initial,RationalTape.initial])
  let b := (1+RationalTape.entriesSize (T.encode n))^d
  have pos : 0 < b := pow_pos (by omega) _
  have exp : (17*C+4)*b = 17*(C*b)+4*b := by ring
  have bl : C*b ≤ (17*C+4)*b := by omega
  have cl : (script n trees U).length ≤ C*b := room.le.trans bs
  have op : C*b+16*(script n trees U).length+4 ≤ (17*C+4)*b := by omega
  exact ⟨t',z',U,rc,⟨bc.1.trans op,GroupOptimization.StarRefinement.Playback.fits_mono bc.2.1 bl,
    fun e he q hq ↦ (bc.2.2 e he q hq).trans bl⟩,out,
    proper,hist.refinement hd.1 hd.2.1 stars unchanged budget.1,events,range⟩

end StarRoute

section StarMachine

open Turing.MultiTapeTM TreePaths
open private TapeCursor TapeCursor.mk TapeCursor.encoding TapeCursor.asTape TapeCursor.cells blankCursor
  BinaryStore BinaryStore.asStore BinaryStore.Extent BinaryStore.Extent.mk BinaryStore.encoding tape_eq
  ratEncoding ratEncoding_eq codeTable_fixed_tapes primitiveFits_mono dualRunner
  DualConfig.result_time DualConfig.encoding DualConfig.initial
  BinaryConfig.advance BinaryConfig.start BinaryConfig.start_time
  auditedPrefixWidth polyAuditedPrefix from GroupOptimization.TU.TreePathRecognition

private def starRefinement_aux_record (xs : List ℚ) : List ℚ × List Bool :=
  (xs,List.replicate xs.length true)

private abbrev starRefinement_aux_codes :=
  encPair (encList ratEncoding) (encList encBool)

private def starRefinement_aux_src (xs : List ℚ) : List Bool :=
  starRefinement_aux_codes (starRefinement_aux_record xs)

private theorem starRefinement_aux_width (xs : List ℚ) :
    RationalTape.entriesSize xs ≤ (starRefinement_aux_src xs).length := by
  have h : RationalTape.entriesSize xs ≤ (encList ratEncoding xs).length := by
    unfold RationalTape.entriesSize
    induction xs with
    | nil => simp
    | cons q xs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,encList_cons,List.length_append,
        length_frame,ratEncoding_eq,RationalTape.length_ratWord]
      unfold RationalTape.ratSize at *
      omega
  simp only [starRefinement_aux_src,starRefinement_aux_codes,starRefinement_aux_record,length_encPair]
  omega

private def starRefinement_aux_store (n : ℕ) (x : List ℚ × List Bool) : BinaryStore n :=
  (fun i ↦ TapeCursor.mk [] (if i.val = 0 then x.1 else []),
   fun i ↦ TapeCursor.mk [] (if i.val = 0 then x.2 else []),false,[],[],[])

open ComputableTidilyInPolyTime in
private theorem starRefinement_aux_fast (n : ℕ) : ComputableTidilyInPolyTime
    (starRefinement_aux_store n) starRefinement_aux_codes (BinaryStore.encoding n) := by
  unfold starRefinement_aux_store BinaryStore.encoding
  apply prod ?_ (prod ?_ (const _))
  · apply pi
    intro i
    have h : ComputableTidilyInPolyTime (fun x : List ℚ × List Bool ↦ if i.val = 0 then x.1 else [])
        starRefinement_aux_codes (encList ratEncoding) := by
      by_cases he : i.val = 0
      · simp only [he,ite_true]; exact fst ..
      · simp only [he,ite_false]; exact const _
    exact ((const [] : ComputableTidilyInPolyTime (fun _ ↦ []) starRefinement_aux_codes
      (encList ratEncoding)).prod h).of_enc_eq fun _ ↦ rfl
  · apply pi
    intro i
    have h : ComputableTidilyInPolyTime (fun x : List ℚ × List Bool ↦ if i.val = 0 then x.2 else [])
        starRefinement_aux_codes (encList encBool) := by
      by_cases he : i.val = 0
      · simp only [he,ite_true]; exact snd ..
      · simp only [he,ite_false]; exact const _
    exact ((const [] : ComputableTidilyInPolyTime (fun _ ↦ []) starRefinement_aux_codes
      (encList encBool)).prod h).of_enc_eq fun _ ↦ rfl

private def starRefinement_aux_begin (xs : List ℚ) :=
  IntegerTape.initial [xs.length] [xs]

private theorem starRefinement_aux_initial (n : ℕ) (xs : List ℚ) (hn : 2 ≤ n) :
    BinaryStore.asStore (starRefinement_aux_store n (starRefinement_aux_record xs)) =
      starRefinement_aux_begin xs := by
  let b := starRefinement_aux_store n (starRefinement_aux_record xs)
  have rat : (BinaryStore.asStore b).rat = (starRefinement_aux_begin xs).rat := by
    funext j
    apply tape_eq (by by_cases hj : j < n <;> simp [b,starRefinement_aux_store,BinaryStore.asStore,
      TapeCursor.asTape,blankCursor,hj,starRefinement_aux_begin,IntegerTape.initial,RationalTape.initial])
    funext i
    cases j with
    | zero =>
      simp [b,starRefinement_aux_store,BinaryStore.asStore,TapeCursor.asTape,
        starRefinement_aux_record,show 0 < n by omega,starRefinement_aux_begin,IntegerTape.initial,
        RationalTape.initial]
      rfl
    | succ j =>
      by_cases h : j + 1 < n <;>
        simp [b,starRefinement_aux_store,BinaryStore.asStore,TapeCursor.asTape,blankCursor,
          h,starRefinement_aux_begin,IntegerTape.initial,RationalTape.initial] <;> rfl
  have bit : (BinaryStore.asStore b).bit = (starRefinement_aux_begin xs).bit := by
    funext j
    apply tape_eq (by by_cases hj : j < n <;> simp [b,starRefinement_aux_store,BinaryStore.asStore,
      TapeCursor.asTape,blankCursor,hj,starRefinement_aux_begin,IntegerTape.initial])
    funext i
    cases j with
    | zero =>
      by_cases hi : i < xs.length
      · simp [b,starRefinement_aux_store,BinaryStore.asStore,TapeCursor.asTape,starRefinement_aux_record,
          show 0 < n by omega,starRefinement_aux_begin,IntegerTape.initial,hi]
      · simp [b,starRefinement_aux_store,BinaryStore.asStore,TapeCursor.asTape,starRefinement_aux_record,
          show 0 < n by omega,starRefinement_aux_begin,IntegerTape.initial,hi]
    | succ j =>
      by_cases h : j + 1 < n <;>
        simp [b,starRefinement_aux_store,BinaryStore.asStore,TapeCursor.asTape,blankCursor,
          h,starRefinement_aux_begin,IntegerTape.initial]
  change BinaryStore.asStore b = _
  unfold BinaryStore.asStore b starRefinement_aux_store starRefinement_aux_begin
    IntegerTape.initial RationalTape.initial at *
  congr 1

private theorem starRefinement_aux_extent (n : ℕ) (xs : List ℚ) :
    BinaryStore.Extent (starRefinement_aux_store n (starRefinement_aux_record xs)) xs.length := by
  refine BinaryStore.Extent.mk ?_ ?_ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) <;>
    intro i <;> by_cases hi : i.val = 0 <;>
    simp [starRefinement_aux_store,starRefinement_aux_record,TapeCursor.cells,hi]

private def starRefinement_aux_runnable (p : IntegerTape.Program) (C d : ℕ) (xs : List ℚ) :=
  let b := C * (1 + RationalTape.entriesSize xs)^d
  ∃ t z, IntegerTape.Executes p (starRefinement_aux_begin xs) t z ∧
    IntegerTape.Within (starRefinement_aux_begin xs) t b b ∧ z.result.1 = []

set_option maxHeartbeats 2400000 in
open ComputableTidilyInPolyTime in
private theorem starRefinement_aux_simulate (p : IntegerTape.Program) (C d : ℕ) :
    ∃ (machine : BitMachine) (c e : ℕ), ∀ (xs : List ℚ) t z,
      let b := C * (1 + RationalTape.entriesSize xs)^d
      IntegerTape.Executes p (starRefinement_aux_begin xs) t z →
      IntegerTape.Within (starRefinement_aux_begin xs) t b b → z.result.1 = [] →
      machine.returns (starRefinement_aux_src xs) (outputBits z.result)
        (c * ((starRefinement_aux_src xs).length + 1)^e) := by
  let X := {xs // starRefinement_aux_runnable p C d xs}
  have run : ∀ a : X, starRefinement_aux_runnable p C d a.val := fun a ↦ a.property
  unfold starRefinement_aux_runnable at run
  dsimp only at run
  choose t z h using run
  have hr := fun a ↦ (h a).1
  have hw := fun a ↦ (h a).2.1
  have htag := fun a ↦ (h a).2.2
  let src : X ↪ IntegerTape.Word := ⟨fun a ↦ starRefinement_aux_src a.val,
    fun _ _ he ↦ Subtype.ext (congrArg Prod.fst (starRefinement_aux_codes.injective he))⟩
  let N (a : X) := (src a).length
  let B (a : X) := C * (1 + RationalTape.entriesSize a.val)^d
  have srcPoly : PolyBounded N (fun a ↦ (src a).length) := PolyBounded.self
  have sizes : PolyBounded N (fun a ↦ RationalTape.entriesSize a.val) :=
    srcPoly.mono fun a ↦ starRefinement_aux_width a.val
  have bp : PolyBounded N B := (PolyBounded.const C).mul (((PolyBounded.const 1).add sizes).pow d)
  have tp : PolyBounded N (fun a ↦ (t a).length) := bp.mono (fun a ↦ (hw a).1)
  have ipoly : PolyBounded N (fun a ↦ a.val.length) :=
    sizes.mono fun _ ↦ Nat.le_add_right _ _
  have read : ComputableTidilyInPolyTime (fun a : X ↦ starRefinement_aux_record a.val)
      src starRefinement_aux_codes := ComputableTidilyInPolyTime.of_eq fun _ ↦ rfl
  let q : IntegerTape.Program := .skip
  let u : IntegerTape.Trace := [.base .tick]
  have runq (a : X) : IntegerTape.Executes q (z a) u (z a) := .next rfl (.refl ..)
  obtain ⟨np, fp⟩ := codeTable_fixed_tapes p
  obtain ⟨nq, fq⟩ := codeTable_fixed_tapes q
  let n := max 2 (max np nq)
  have le : 2 ≤ n := le_max_left ..
  have fs (op) (h) := primitiveFits_mono (fp op h) ((le_max_left np nq).trans (le_max_right 2 _))
  have fg (op) (h) := primitiveFits_mono (fq op h) ((le_max_right np nq).trans (le_max_right 2 _))
  obtain ⟨k, Q, finite, replay, c, e, run⟩ := dualRunner p q n fs fg
  have store := (starRefinement_aux_fast n).comp read
  have init : ComputableTidilyInPolyTime
      (fun a : X ↦ DualConfig.initial p (starRefinement_aux_store n (starRefinement_aux_record a.val)) [])
      src (DualConfig.encoding n) := by
    let cfg := (BinaryConfig.start_time p n).comp (store.prod (const []))
    exact (const false).prod (cfg.prod (const _))
  obtain ⟨it, is, ip, _, ki, Qi, iFinite, prep, inputRun⟩ := init
  obtain ⟨ot, os, op, _, ko, Qo, oFinite, answer, readOut⟩ := DualConfig.result_time n
  let b (a : X) := starRefinement_aux_store n (starRefinement_aux_record a.val)
  let prepared (a : X) := DualConfig.initial p (b a) []
  let finished (a : X) :=
    let mid := (BinaryConfig.advance p)^[(t a).length] (BinaryConfig.start p (b a) [])
    (true, (BinaryConfig.advance q)^[u.length] (BinaryConfig.start q mid.2.1 []), (mid.2.2, ([] : IntegerTape.Word)))
  let bound (a : X) := auditedPrefixWidth p q n (a.val.length)
    (B a) (t a).length u.length 0
  let midTime (a : X) := c * ((t a).length + u.length + 2) * (bound a + 1)^e
  have actual (a : X) := run (b a) _ (z a) (z a) (t a) u a.val.length (B a) []
    (starRefinement_aux_initial n a.val le) (starRefinement_aux_extent n a.val) (hw a).2.1
    (by
      intro event he
      rcases List.mem_append.mp he with he|he
      · exact (hw a).2.2 event he
      · obtain rfl := List.mem_singleton.mp he
        simp [IntegerTape.Event.rationals,RationalTape.Event.rational]) (hr a) (runq a)
  have exe (a : X) : (DualConfig.encoding n (prepared a)).length ≤ bound a ∧
      (DualConfig.encoding n (finished a)).length ≤ bound a ∧
      ∃ S, replay.ComputesTidilyInTimeAndSpace (DualConfig.encoding n (prepared a))
        (DualConfig.encoding n (finished a)) (midTime a) S := (actual a).2
  let allTime (a : X) := it a + midTime a + 4 * (DualConfig.encoding n (prepared a)).length + 9 +
    ot (finished a) + 4 * (DualConfig.encoding n (finished a)).length + 9
  let allSpace (a : X) := is a + (exe a).2.2.choose + 5 * (DualConfig.encoding n (prepared a)).length +
    (6 * max ki k + 20) + os (finished a) + 5 * (DualConfig.encoding n (finished a)).length +
      (6 * max (max ki k + 2) ko + 20)
  have work : ComputableInTimeAndSpace (fun a ↦ outputBits (z a).result)
      src encBits allTime allSpace := by
    let final := answer.comp (replay.comp prep true) true
    refine ⟨_, _, inferInstance, final, fun a ↦ ?_⟩
    have prior := (inputRun a).comp (exe a).2.2.choose_spec true
    have out := (prior.comp (readOut (finished a)) true).computesInTimeAndSpace
    have hne : (z a).result ≠ rejected := by
      intro h
      have ht := htag a
      rw [h] at ht
      contradiction
    have he := (actual a).1
    simp only [publicResult,ite_eq_right hne] at he
    dsimp only
    rw [← he]
    exact out
  let nat (k : ℕ) := PolyBounded.const (size := N) k
  have poly : PolyBounded N bound := polyAuditedPrefix p q n ipoly bp tp (nat u.length) (nat 0)
  have prepSize := poly.mono (fun a ↦ (exe a).1)
  have finalSize := poly.mono (fun a ↦ (exe a).2.1)
  have midPoly : PolyBounded N midTime :=
    ((nat c).mul ((tp.add (nat u.length)).add (nat 2))).mul ((poly.add (nat 1)).pow e)
  have wholePoly : PolyBounded N allTime :=
    ((((((ip.comp srcPoly).add midPoly).add ((nat 4).mul prepSize)).add (nat 9)).add
      (op.comp finalSize)).add ((nat 4).mul finalSize)).add (nat 9)
  obtain ⟨K, D, large⟩ := wholePoly.exists_le
  obtain ⟨machine, returns⟩ := TreePaths.bitMachine_of_computable work
  refine ⟨machine,K,D,?_⟩
  intro xs tr w bound hrun hfit hempty
  let a : X := ⟨xs,tr,w,hrun,hfit,hempty⟩
  have he : z a = w := (IntegerTape.determinism none p _ _ _ _ _ (hr a) hrun).2
  obtain ⟨steps,time,result⟩ := returns a
  rw [← he]
  exact ⟨steps,time.trans (large a),result⟩

end StarMachine

section StarInputCode

open Turing.MultiTapeTM GroupSFM.Machine.Tape
open private ratEncoding ratEncoding_eq from GroupOptimization.TU.TreePathRecognition
open private graphRealization_aux_flatten graphRealization_aux_ofFn graphRealization_aux_decode from
  GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition

open private ternary_of_tu from GroupOptimization.TU.SignedFactorization

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private abbrev starRefinement_aux_stream (xs : List ℚ) := bits (encList ratEncoding xs)

private theorem starRefinement_aux_concat {a b : Ω → List ℚ}
    (ha : Seed.SP E (fun i ↦ starRefinement_aux_stream (a i)))
    (hb : Seed.SP E (fun i ↦ starRefinement_aux_stream (b i))) :
    Seed.SP E (fun i ↦ starRefinement_aux_stream (a i ++ b i)) := by
  refine (ha.append hb).congr fun i ↦ ?_
  have pack (xs ys : List ℚ) :
      encList ratEncoding (xs ++ ys) = encList ratEncoding xs ++ encList ratEncoding ys := by
    induction xs with
    | nil => simp
    | cons q xs ih => simp [encList_cons,ih]
  rw [starRefinement_aux_stream,pack]

private theorem starRefinement_aux_single {a : Ω → ℚ}
    (ha : Seed.SP E (fun i ↦ bits (RationalTape.ratWord (a i)))) :
    Seed.SP E (fun i ↦ starRefinement_aux_stream [a i]) :=
  ha.graphRealization_aux_bitFrame.congr fun _ ↦ by
    simp [starRefinement_aux_stream,encList_cons,ratEncoding_eq]

private theorem starRefinement_aux_nat (h : Seed.SP E (fun i ↦ .idx (n i))) :
    Seed.SP E (fun i ↦ starRefinement_aux_stream [(n i : ℚ)]) := by
  apply starRefinement_aux_single
  have num := h.graphRealization_aux_bitHeader.graphRealization_aux_cons (Seed.Run.no E)
  refine (num.graphRealization_aux_bitFrame.append (Seed.Run.graphRealization_aux_fixedBits E
    (encNat 1))).congr fun i ↦ ?_
  simp [RationalTape.ratWord,encPair_apply,show ∀ n : ℕ, ¬ (n : ℤ) < 0 from fun n ↦ by omega,bits]

private theorem starRefinement_aux_entry {z : Ω → ℤ}
    (h : Seed.SP E (fun i ↦ .rat (z i))) (hz : ∀ i, Polyhedra.Ternary (z i)) :
    Seed.SP E (fun i ↦ starRefinement_aux_stream [(z i : ℚ)]) := by
  apply starRefinement_aux_single
  have zero : Seed.SP E (fun _ ↦ .rat 0) := (h.subQ h).congr fun _ ↦ by simp
  let fixed := fun q ↦ Seed.Run.graphRealization_aux_fixedBits E (RationalTape.ratWord q)
  refine ((h.ltQ zero).ite (fixed (-1)) ((zero.ltQ h).ite (fixed 1)
    (fixed 0))).congr fun i ↦ ?_
  rcases hz i with h' | h' | h' <;> norm_num [h']

private theorem starRefinement_aux_pack {A : Ω → Type} {x : ∀ u, List (A u)}
    {e : ∀ u, A u → Value} {v : ∀ u, A u → List ℚ}
    (h : Seed.SP E (fun i ↦ .list (e i) (x i)))
    (f : ∀ D : Env (Steps fun u ↦ (x u).length), Seed.Lift D E Sigma.fst →
      Seed.SP D (fun i ↦ e i.1 ((x i.1).get i.2)) →
      Seed.SP D (fun i ↦ starRefinement_aux_stream (v i.1 ((x i.1).get i.2)))) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream ((x u).flatMap (v u))) := by
  have l := h.listMap (f := fun i a ↦ encList ratEncoding (v i a)) (d := fun _ ↦ bits) f
  refine (graphRealization_aux_flatten l).congr fun u ↦ ?_
  have eq (xs : List (A u)) :
      (xs.map (fun a ↦ encList ratEncoding (v u a))).flatten =
        encList ratEncoding (xs.flatMap (v u)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.map_cons,List.flatten_cons,ih]
      have join (ys zs : List ℚ) :
          encList ratEncoding (ys ++ zs) = encList ratEncoding ys ++ encList ratEncoding zs := by
        induction ys with
        | nil => simp
        | cons q ys hh => simp [encList_cons,hh]
      exact (join _ _).symm
  exact congrArg bits (eq _)

private theorem starRefinement_aux_table {v : ∀ i, Fin (n i) → List ℚ}
    (h : Seed.SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Seed.Lift D E Sigma.fst → Seed.SP D (fun i ↦ .idx i.2.val) →
      Seed.SP D (fun i ↦ starRefinement_aux_stream (v i.1 i.2))) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream (List.ofFn (v u)).flatten) := by
  have rows : Seed.SP E (fun u ↦ .list starRefinement_aux_stream (List.ofFn (v u))) :=
    graphRealization_aux_ofFn (h.vec body)
  exact (starRefinement_aux_pack (v := fun _ ↦ id) rows (fun _ _ he ↦ he)).congr
    fun i ↦ by simp [List.flatMap_def]

private theorem starRefinement_aux_singles {r : ℕ} (v : Fin r → ℚ) :
    (List.ofFn (fun j ↦ [v j])).flatten = List.ofFn v := by
  have p (xs : List ℚ) : (xs.map (fun q ↦ [q])).flatten = xs := by
    induction xs <;> simp_all
  simpa [List.map_ofFn,Function.comp_def] using p (List.ofFn v)

private theorem starRefinement_aux_nums {x : ∀ u, Fin (n u) → ℕ}
    (h : Seed.SP E (fun u ↦ .vec (n u) fun i ↦ .idx (x u i))) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream (List.ofFn fun i ↦ (x u i : ℚ))) := by
  refine (starRefinement_aux_table (v := fun u i ↦ [(x u i : ℚ)]) h.len
    (fun D l hi ↦ starRefinement_aux_nat ((h.pull l).get (i := fun i ↦ i.2) hi))).congr ?_
  intro u
  rw [starRefinement_aux_singles]

private theorem starRefinement_aux_matrix {m : Ω → ℕ}
    {A : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℤ}
    (h : Seed.SP E (fun u ↦ .integerMatrix (A u))) (ht : ∀ u, TU (A u)) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream (RationalSolve.rowMajor (overQ (A u)))) := by
  apply starRefinement_aux_table h.len
  intro D l hi
  have row := (h.pull l).get (i := fun i ↦ i.2) hi
  refine (starRefinement_aux_table (v := fun i j ↦ [((A i.1 i.2 j) : ℚ)]) row.len ?_).congr ?_
  · intro F f hj
    exact starRefinement_aux_entry ((row.pull f).get (i := fun j ↦ j.2) hj)
      (fun j ↦ ternary_of_tu (ht j.1.1) j.1.2 j.2)
  · intro i
    congr 1
    exact starRefinement_aux_singles ((overQ (A i.1)) i.2)

def starRefinement_aux_linkVal (l : Link) : Value :=
  .pair (.pair (.idx l.id) (.pair (.idx l.left) (.idx l.right))) (.ofList .idx l.keys)

private theorem starRefinement_aux_linkCode {l : Ω → Link}
    (h : Seed.SP E (fun i ↦ starRefinement_aux_linkVal (l i))) :
    Seed.SP E (fun i ↦ starRefinement_aux_stream (starRefinement_aux_link (l i)).encode) := by
  have keys : Seed.SP E (fun i ↦ .list .idx (l i).keys) := h.snd
  have data := starRefinement_aux_pack (v := fun _ (q : ℕ) ↦ [(q : ℚ)]) keys
    (fun D _ hq ↦ starRefinement_aux_nat hq)
  have hd : Seed.SP E (fun i ↦ starRefinement_aux_stream ((l i).keys.map Nat.cast)) := by
    refine data.congr fun i ↦ ?_
    have p (xs : List ℕ) : xs.flatMap (fun q : ℕ ↦ [(q : ℚ)]) = xs.map Nat.cast := by
      induction xs <;> simp_all
    rw [p]
  have code := starRefinement_aux_concat (starRefinement_aux_nat h.fst.fst)
    (starRefinement_aux_concat (starRefinement_aux_nat h.fst.snd.fst)
      (starRefinement_aux_concat (starRefinement_aux_nat h.fst.snd.snd)
        (starRefinement_aux_concat (starRefinement_aux_nat keys.len) hd)))
  exact code

private def starRefinement_aux_tag (b : Bag) : ℕ :=
  match b.kind with
  | .graphic .. => 1
  | .cographic .. => 2
  | .sporadic .. => 3

private def starRefinement_aux_tail (b : Bag) : List ℚ :=
  match b.kind with
  | .cographic v H => [1,(v : ℚ)] ++ IntegerTape.idArray H.tail ++ IntegerTape.idArray H.head
  | _ => [2,(b.rows : ℚ)] ++ RationalSolve.rowMajor (overQ b.A)

private theorem starRefinement_aux_display {b : Ω → Bag}
    (h : Seed.SP E (fun u ↦ (b u).encode)) (ht : ∀ u, TU (b u).A) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream (starRefinement_aux_tail (b u))) := by
  let display (a : Bag) := match a.kind with
    | .graphic _ G => Value.pair (.idx 1) (graphInput G.tail G.head)
    | .cographic _ H => Value.pair (.idx 2) (graphInput H.tail H.head)
    | .sporadic cls => Value.pair (.idx 3) (.vec a.cols fun i ↦ .idx (cls i).val)
  have showD : Seed.SP E (fun u ↦ display (b u)) := h.snd.snd
  have tag : Seed.SP E (fun u ↦ .idx (starRefinement_aux_tag (b u))) := by
    have p (a : Bag) : ∃ payload, display a =
        .pair (.idx (starRefinement_aux_tag a)) payload := by
      unfold display starRefinement_aux_tag
      cases a.kind <;> exact ⟨_,rfl⟩
    choose payload hp using p
    exact (showD.congr (fun u ↦ hp (b u))).fst
  let C := fun u ↦ starRefinement_aux_tag (b u) = 2
  apply (tag.eq (Seed.Run.const E 2)).branch
  · have ex (i : {u // C u}) :
        ∃ v G, (b i.val).kind = Kind.cographic v G := by
      have hi := i.2
      unfold C starRefinement_aux_tag at hi
      cases hk : (b i.val).kind <;> simp [hk] at hi ⊢
    choose v G hg using ex
    have graph : Seed.SP (E.on C) (fun i ↦ Value.pair (.idx 2)
        (graphInput (G i).tail (G i).head)) :=
      (showD.pull (Seed.liftOn E C)).congr fun i ↦ by simp [display,hg]
    have data := starRefinement_aux_concat (starRefinement_aux_nat (Seed.Run.one (E.on C)))
      (starRefinement_aux_nat graph.snd.fst)
    have left := starRefinement_aux_nums (x := fun i j ↦ ((G i).tail j).val) graph.snd.snd.fst
    have right := starRefinement_aux_nums (x := fun i j ↦ ((G i).head j).val) graph.snd.snd.snd
    refine (starRefinement_aux_concat (starRefinement_aux_concat data left) right).congr fun i ↦ ?_
    simp [starRefinement_aux_tail,hg,IntegerTape.idArray]
  · have mat : Seed.SP E (fun u ↦ .integerMatrix (b u).A) := h.fst.snd
    have data := starRefinement_aux_concat (starRefinement_aux_nat (Seed.Run.const E 2))
      (starRefinement_aux_nat mat.len)
    have out := starRefinement_aux_concat data (starRefinement_aux_matrix mat ht)
    refine (out.pull (Seed.liftOn E fun u ↦ ¬ C u)).congr fun i ↦ ?_
    have hi := i.2
    unfold C starRefinement_aux_tag at hi
    cases hk : (b i.val).kind <;> simp [hk,starRefinement_aux_tail] at hi ⊢

theorem starRefinement_aux_bagCode {b : Ω → Bag}
    (h : Seed.SP E (fun u ↦ (b u).encode)) (ht : ∀ u, TU (b u).A) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream (starRefinement_aux_bag (b u)).encode) := by
  have ls : Seed.SP E (fun u ↦ .vec (b u).cols fun j ↦
      .pair (.idx ((b u).label j)) (.bit ((b u).neg j))) := h.snd.fst
  have labels := starRefinement_aux_nums (x := fun u ↦ (b u).label)
    (ls.len.vec fun _ l hi ↦ ((ls.pull l).get (i := fun i ↦ i.2) hi).fst)
  have signs := starRefinement_aux_nums (x := fun _ _ ↦ 0)
    (ls.len.vec fun D _ _ ↦ Seed.Run.zero D)
  have head := starRefinement_aux_concat (starRefinement_aux_nat h.fst.fst)
    (starRefinement_aux_nat ls.len)
  have slots := starRefinement_aux_concat (starRefinement_aux_concat head labels) signs
  refine (starRefinement_aux_concat slots (starRefinement_aux_display h ht)).congr fun u ↦ ?_
  unfold StarRefinement.Bag.encode starRefinement_aux_tail starRefinement_aux_bag
  cases (b u).kind <;> simp [overQ]

private theorem starRefinement_aux_inputStream {S : Ω → SignedTree}
    (h : Seed.SP E (fun u ↦ (S u).encode (n u))) (hs : ∀ u, (S u).Valid (n u) false) :
    Seed.SP E (fun u ↦ starRefinement_aux_stream ((starRefinement_aux_tree (S u)).encode (n u))) := by
  let xs := fun u ↦ (starRefinement_aux_tree (S u)).encode (n u)
  have b : Seed.SP E (fun u ↦ .list Bag.encode (S u).bags) := h.snd.fst
  have l : Seed.SP E (fun u ↦ .list starRefinement_aux_linkVal (S u).links) := h.snd.snd
  have bc := starRefinement_aux_pack
    (v := fun _ a ↦ (starRefinement_aux_bag a).encode) b
    (fun D _ hb ↦ starRefinement_aux_bagCode hb fun i ↦
      ((hs i.1).2.2 _ (List.get_mem ..)).1)
  have lc := starRefinement_aux_pack
    (v := fun _ a ↦ (starRefinement_aux_link a).encode) l
    (fun D _ hl ↦ starRefinement_aux_linkCode hl)
  have dim := starRefinement_aux_concat (starRefinement_aux_nat h.fst)
    (starRefinement_aux_concat (starRefinement_aux_nat b.len) (starRefinement_aux_nat l.len))
  have data : Seed.SP E (fun u ↦ starRefinement_aux_stream (xs u)) := by
    refine (starRefinement_aux_concat (starRefinement_aux_concat dim bc) lc).congr fun u ↦ ?_
    simp [xs,starRefinement_aux_tree,StarRefinement.SumTree.encode,List.flatMap_map]
  exact data

private theorem starRefinement_aux_inputCode {S : Ω → SignedTree}
    (h : Seed.SP E (fun u ↦ (S u).encode (n u))) (hs : ∀ u, (S u).Valid (n u) false) :
    Seed.SP E (fun u ↦ bits (starRefinement_aux_src ((starRefinement_aux_tree (S u)).encode (n u)))) := by
  let xs := fun u ↦ (starRefinement_aux_tree (S u)).encode (n u)
  have data := starRefinement_aux_inputStream h hs
  have len := (signedFactorization_aux_parse (enc := ratEncoding) (l := xs) data).len
  exact data.graphRealization_aux_bitFrame.append
    (signedFactorization_aux_listEnc (signedFactorization_aux_unary len))

/-- Obtain a proper star display with a recorded derivation and polynomially bounded
indices. The result lists the rational fields in bag order and then link order. -/
private theorem starRefinement_aux_compute {S : Ω → SignedTree}
    (h : Seed.SP E (fun u ↦ (S u).encode (n u))) (hs : ∀ u, (S u).Valid (n u) false) :
    ∃ U : Ω → StarRefinement.SumTree,
      Seed.SP E (fun u ↦ packets (((U u).encode (n u)).map RationalTape.ratWord)) ∧
      ∀ u, let T := starRefinement_aux_tree (S u)
           (U u).proper (n u) ∧ (∃ seen, StarRefinement.Refinement (n u) T (U u) seen ∧
            Relation.ReflTransGen (starRefinement_aux_event (n u) T) T (U u)) ∧
            LaminarTrees.Star.Range (T.encode (n u)) ((U u).encode (n u)) := by
  obtain ⟨p,C,d,_,run⟩ := starRefinement_aux_route
  obtain ⟨B,c,e,H⟩ := starRefinement_aux_simulate p C d
  choose t y U ht using fun u ↦ run (n u) (S u) (hs u)
  have inp := starRefinement_aux_inputCode h hs
  have clock := (Seed.Run.const E c).mul ((inp.len.add (Seed.Run.one E)).graphRealization_aux_powIndex e)
  have raw := Seed.Run.graphRealization_aux_bitMachineReturns B inp clock
    (fun u ↦ H _ (t u) (y u) (ht u).1 (ht u).2.1 (by rw [(ht u).2.2.1]))
  refine ⟨U,?_,fun u ↦ ⟨(ht u).2.2.2.1,⟨_,(ht u).2.2.2.2.1,(ht u).2.2.2.2.2.1⟩,(ht u).2.2.2.2.2.2⟩⟩
  refine raw.graphRealization_aux_bitFields.graphRealization_aux_listTail.congr fun u ↦ ?_
  simp only [(ht u).2.2.1,TreePaths.outputBits,encPair_apply,fields_frame,encBits_apply,fields_list,
    List.tail_cons]

theorem starRefinement_aux_marks (S : SignedTree) :
    (starRefinement_aux_tree S).triangleIncidences = S.t₀ := by
  have hf : StarRefinement.Bag.isCographic ∘ starRefinement_aux_bag = Bag.cographic := by
    funext b
    simp only [Function.comp_apply,starRefinement_aux_bag,StarRefinement.Bag.isCographic,Bag.cographic]
    cases b.kind <;> rfl
  unfold StarRefinement.SumTree.triangleIncidences starRefinement_aux_tree SignedTree.t₀
  rw [List.filter_map,hf,List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro b _
  rw [Function.comp_apply,List.countP_map,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro l hl
  apply Bool.eq_iff_iff.mpr
  simp [starRefinement_aux_bag,starRefinement_aux_link,VirtualTriangle,Link.atBag,hl]
  grind

end StarInputCode

section StarFields

open Turing.MultiTapeTM GroupSFM.Machine.Tape
open LaminarTrees.Machine
open private ratEncoding from GroupOptimization.TU.TreePathRecognition
open private graphRealization_aux_decode from GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition

private def starRefinement_aux_matrices (U : StarRefinement.SumTree) : Prop :=
  ∀ b ∈ U.bags, ∀ r (A : Matrix (Fin r) (Fin b.edges) ℤ), b.rep = .matrix r A → TU A

theorem starRefinement_aux_sourceTU {S : SignedTree} {n : ℕ} (hs : S.Valid n false) :
    starRefinement_aux_matrices (starRefinement_aux_tree S) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  intro r A he
  simp only [starRefinement_aux_bag] at he
  cases hk : b.kind <;> rw [hk] at he <;> cases he <;> exact (hs.2.2 _ hb).1

private theorem starRefinement_aux_outputTU {S U : StarRefinement.SumTree}
    (h : starRefinement_aux_matrices S) (g : StarRefinement.StarOutput S U) :
    starRefinement_aux_matrices U := by
  intro b hb r A he
  have k := g.2 b hb
  rw [he] at k
  exact h b k r A he

private theorem starRefinement_aux_answer (n : ℕ) {U : StarRefinement.SumTree}
    (h : starRefinement_aux_matrices U) :
    (LaminarTrees.Star.answer n U).map LaminarTrees.Bus.val = U.encode n := by
  have bags : (U.bags.flatMap LaminarTrees.Data.bag).map LaminarTrees.Bus.val =
      U.bags.flatMap StarRefinement.Bag.encode := by
    rw [List.map_flatMap]
    exact flat_eq _ _ _ fun a ha ↦ LaminarTrees.Data.bag_eq a (h a ha)
  have links : (U.links.flatMap (edgeData ∘ edge)).map LaminarTrees.Bus.val =
      U.links.flatMap StarRefinement.Link.encode := by
    rw [List.map_flatMap]
    exact flat_eq _ _ _ fun a _ ↦ edgeData_eq a
  simp only [LaminarTrees.Star.answer,List.map_append,bags,links,List.map_cons,List.map_nil,
    LaminarTrees.Bus.val_succ,StarRefinement.SumTree.encode]

private theorem starRefinement_aux_word {α : Type} {x : α} {xs : List α} (e : α → Value)
    (h : x ∈ xs) : (e x).words ≤ (Value.ofList e xs).words := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact (Finset.single_le_sum (f := fun j ↦ (e (xs.get j)).words)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by simp [Value.ofList,Value.words]; omega)

open LaminarTrees.Data in
theorem starRefinement_aux_bagBound (b : Bag) (k : ℕ)
    (h : k ∈ bag (starRefinement_aux_bag b)) : k ≤ b.encode.words + 3 := by
  have label (j : Fin b.cols) : b.label j ≤ b.encode.words := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun i ↦ ((Value.idx (b.label i)).pair (.bit (b.neg i))).words)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [Bag.encode,Value.words] at h ⊢
    omega
  have size : b.id + b.cols + b.rows ≤ b.encode.words := by
    simp only [Bag.encode,Value.words,Value.integerMatrix]
    omega
  rcases List.mem_append.mp h with h | h
  · simp only [prefixData,starRefinement_aux_bag,List.length_ofFn,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,numbers,flags,List.mem_map,List.mem_ofFn] at h
    rcases h with ((h|h)|⟨x,⟨j,rfl⟩,rfl⟩)|⟨x,_,rfl⟩
    · omega
    · omega
    · have := label j
      omega
    · split <;> omega
  · have dig {v : ℕ} (H : Polyhedra.Digraph v b.cols) (he : b.kind = .cographic v H)
        (hk : k ∈ graphData 2 H) : k ≤ b.encode.words + 3 := by
      have : v ≤ b.encode.words := by
        simp only [Bag.encode,he,graphInput,Value.words]
        omega
      simp only [graphData,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,numbers,
        index,List.mem_map,List.mem_ofFn] at hk
      rcases hk with ((h|h)|⟨x,⟨i,rfl⟩,rfl⟩)|⟨x,⟨i,rfl⟩,rfl⟩
      · omega
      · omega
      · have := (H.tail i).isLt
        omega
      · have := (H.head i).isLt
        omega
    have mat (hk : k ∈ [3,b.rows+1] ++ entries (table b.A)) : k ≤ b.encode.words + 3 := by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,entries,List.mem_map] at hk
      rcases hk with (h|h)|⟨c,_,rfl⟩
      · omega
      · omega
      · unfold digit
        split_ifs <;> omega
    simp only [starRefinement_aux_bag] at h
    cases he : b.kind with
    | graphic | sporadic => rw [he] at h; exact mat h
    | cographic v H => rw [he] at h; exact dig H he h

private theorem starRefinement_aux_linkBound (l : Link) (k : ℕ)
    (h : k ∈ edgeData (edge (starRefinement_aux_link l))) :
    k ≤ (starRefinement_aux_linkVal l).words := by
  simp only [edgeData,edge,starRefinement_aux_link,LaminarTrees.Data.numbers,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
  rcases h with (h|h|h|h)|⟨a,ha,rfl⟩
  all_goals simp only [starRefinement_aux_linkVal,Value.words,Value.ofList]
  all_goals try omega
  have := starRefinement_aux_word Value.idx ha
  simp only [Value.words,Value.ofList] at this
  omega

private theorem starRefinement_aux_bound (S : SignedTree) (n k : ℕ)
    (h : k ∈ LaminarTrees.Star.answer n (starRefinement_aux_tree S)) :
    k ≤ (S.encode n).words + 3 := by
  have sz : n + S.bags.length + S.links.length ≤ (S.encode n).words := by
    simp only [SignedSumTrees.SignedTree.encode,Value.ofList,Value.words]
    omega
  simp only [LaminarTrees.Star.answer,starRefinement_aux_tree,List.length_map,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,List.mem_map] at h
  rcases h with ((h|h|h)|⟨a,⟨b,hb,rfl⟩,ha⟩)|⟨a,⟨l,hl,rfl⟩,ha⟩
  · omega
  · omega
  · omega
  · have := starRefinement_aux_bagBound b k ha
    have := starRefinement_aux_word Bag.encode hb
    change k ≤ n + 1 + (((Value.ofList Bag.encode S.bags).words +
      (Value.ofList starRefinement_aux_linkVal S.links).words + 1)) + 1 + 3
    omega
  · have := starRefinement_aux_linkBound l k ha
    have := starRefinement_aux_word starRefinement_aux_linkVal hl
    change k ≤ n + 1 + (((Value.ofList Bag.encode S.bags).words +
      (Value.ofList starRefinement_aux_linkVal S.links).words + 1)) + 1 + 3
    omega

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private theorem starRefinement_aux_unpackNat {k : Ω → ℕ}
    (h : Seed.SP E (fun i ↦ bits (RationalTape.ratWord (LaminarTrees.Bus.val (k i)))))
    (ht : Time E.N k) : Seed.SP E (fun i ↦ .idx (k i)) := by
  have sign : Seed.SP E (fun i ↦ .bit (decide (k i = 0))) := by
    refine ((h.graphRealization_aux_bitFields.graphRealization_aux_listHead
      (Seed.Run.graphRealization_aux_fixedBits E [])).graphRealization_aux_listHead
      (Seed.Run.no E)).congr fun i ↦ ?_
    simp only [RationalTape.ratWord,encPair_apply,fields_frame,List.headD_cons,encBits_apply]
    cases k i with
    | zero => norm_num
    | succ a => simp [show ¬ (a : ℤ) < 0 by omega]
  apply sign.branch
  · exact (Seed.Run.zero _).congr fun i ↦ congrArg Value.idx i.2.symm
  · let C := fun i ↦ ¬ k i = 0
    have val : Seed.SP (E.on C) (fun i ↦ bits (RationalTape.ratWord (↑(k i.val - 1) : ℚ))) :=
      (h.pull (Seed.liftOn E C)).congr fun i ↦ by
        have hn := i.2
        unfold C at hn
        cases hx : k i.val with
        | zero => contradiction
        | succ a => simp
    have bound : Time (E.on C).N (fun i ↦ k i.val - 1) :=
      (ht.pull Subtype.val).mono fun _ ↦ Nat.sub_le _ _
    exact ((graphRealization_aux_decode val bound).add (Seed.Run.one _)).congr fun i ↦ by
      have hn := i.2
      unfold C at hn
      rw [Nat.sub_add_cancel (by omega)]

theorem starRefinement_aux_unpack {xs : Ω → List ℕ} {B : Ω → ℕ}
    (h : Seed.SP E (fun i ↦ packets (((xs i).map LaminarTrees.Bus.val).map RationalTape.ratWord)))
    (ht : Time E.N B) (hb : ∀ u, ∀ k ∈ xs u, k ≤ B u) :
    Seed.SP E (fun i ↦ .list .idx (xs i)) := by
  let code := fun k ↦ bits (RationalTape.ratWord (LaminarTrees.Bus.val k))
  have hx : Seed.SP E (fun u ↦ .list code (xs u)) :=
    h.congr fun _ ↦ by rw [packets,Value.list_map,Value.list_map]
  refine hx.len.vec ?_
  intro D l hi
  have digit := (hx.pull l).listGet (i := fun i ↦ i.2) hi
  apply starRefinement_aux_unpackNat digit
  rw [l.dim]
  exact (ht.pull Sigma.fst).mono (fun i ↦ hb i.1 _ (List.get_mem _ i.2))

theorem starRefinement_aux_numbers {S : Ω → SignedTree}
    (h : Seed.SP E (fun u ↦ (S u).encode (n u))) (hs : ∀ u, (S u).Valid (n u) false) :
    ∃ U : Ω → StarRefinement.SumTree,
      Seed.SP E (fun u ↦ .list .idx (LaminarTrees.Star.answer (n u) (U u))) ∧
      ∀ u, (U u).proper (n u) ∧
        ∃ seen, StarRefinement.Refinement (n u) (starRefinement_aux_tree (S u)) (U u) seen ∧
          Relation.ReflTransGen (starRefinement_aux_event (n u) (starRefinement_aux_tree (S u)))
            (starRefinement_aux_tree (S u)) (U u) := by
  obtain ⟨U,output,spec⟩ := starRefinement_aux_compute h hs
  refine ⟨U,?_,fun i ↦ ⟨(spec i).1,(spec i).2.1⟩⟩
  let src := fun i ↦ (starRefinement_aux_tree (S i)).encode (n i)
  have result (i) : (LaminarTrees.Star.answer (n i) (U i)).map LaminarTrees.Bus.val =
      (U i).encode (n i) := by
    obtain ⟨_,⟨_,hr,_⟩,_⟩ := spec i
    exact starRefinement_aux_answer _ (starRefinement_aux_outputTU
      (starRefinement_aux_sourceTU (hs i)) hr.1)
  have len : Time E.N (fun i ↦ (src i).length) :=
    (signedFactorization_aux_parse (enc := ratEncoding) (l := src)
      (starRefinement_aux_inputStream h hs)).len.idx_time
  refine starRefinement_aux_unpack (output.congr fun i ↦ by rw [result])
    ((h.words.add (((len.add (.const 4)).pow 8))).add (.const 4)) ?_
  intro i k hk
  have mem := List.mem_map_of_mem (f := LaminarTrees.Bus.val) hk
  rw [result] at mem
  rcases (spec i).2.2.2 _ mem with zero | old | ⟨j,le,eq⟩
  · have : k = 1 := LaminarTrees.Star.val_inj (zero.trans (by simp))
    omega
  · rw [← starRefinement_aux_answer _ (starRefinement_aux_sourceTU (hs i))] at old
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp old
    have := LaminarTrees.Star.val_inj eq
    have := starRefinement_aux_bound _ _ _ hj
    omega
  · have : j+1 = k := LaminarTrees.Star.val_inj ((LaminarTrees.Bus.val_succ _).trans eq)
    change j ≤ ((src i).length+4)^8 at le
    omega

open private graphRealization_aux_flatten from GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition

private theorem starRefinement_aux_unaryIn {xs : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx (xs i))) :
    Seed.SP E (fun i ↦ bits (encList encUnary (xs i))) := by
  have each := h.listMap (f := fun _ a ↦ frame (encUnary a)) (d := fun _ ↦ bits)
    (fun _ _ ha ↦ (signedFactorization_aux_unary ha).graphRealization_aux_bitFrame)
  refine (graphRealization_aux_flatten each).congr fun i ↦ ?_
  have eq (l : List ℕ) : (l.map (fun a ↦ frame (encUnary a))).flatten = encList encUnary l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.flatten_cons,ih,encList_cons]
  rw [eq]

private theorem starRefinement_aux_unaryOut {xs : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ bits (encList encUnary (xs i)))) :
    Seed.SP E (fun i ↦ .list .idx (xs i)) := by
  have parsed := signedFactorization_aux_parse (l := xs) (enc := encUnary) h
  refine parsed.len.vec ?_
  intro D l hi
  exact ((parsed.pull l).listGet (i := fun i ↦ i.2) hi).len.congr fun _ ↦ by simp

theorem starRefinement_aux_lift {xs : Ω → List ℕ}
    {f : List ℕ → List ℕ}
    (hf : ComputableTidilyInPolyTime f (encList encUnary) (encList encUnary))
    (h : Seed.SP E (fun i ↦ .list .idx (xs i))) :
    Seed.SP E (fun i ↦ .list .idx (f (xs i))) :=
  starRefinement_aux_unaryOut (signedFactorization_aux_machine (u := xs) hf
    (starRefinement_aux_unaryIn h))

theorem starRefinement_aux_liftAt {xs : Ω → List ℕ}
    {f : List ℕ × ℕ → List ℕ}
    (hf : ComputableTidilyInPolyTime f (encPair (encList encUnary) encUnary) (encList encUnary))
    (h : Seed.SP E (fun i ↦ .list .idx (xs i))) (hn : Seed.SP E (fun i ↦ .idx (n i))) :
    Seed.SP E (fun i ↦ .list .idx (f (xs i,n i))) := by
  have word := (starRefinement_aux_unaryIn h).graphRealization_aux_bitFrame.append
    (signedFactorization_aux_unary hn)
  exact starRefinement_aux_unaryOut
    (signedFactorization_aux_machine (u := fun i ↦ (xs i,n i)) hf word)

open LaminarTrees.Extra
open private Wire Wire.enc Fast fast_pair fast_comp fast_id fast_const fast_fst fast_snd fast_range
  from GroupOptimization.TU.SignedFactorization

private def starRefinement_aux_stepLink (xs : List ℕ) : List ℕ :=
  xs.drop (4 + num xs 3)

private def starRefinement_aux_nthLink (xs : List ℕ) (i : ℕ) :=
  (List.range i).foldl (fun acc _ ↦ starRefinement_aux_stepLink acc) xs

open ComputableTidilyInPolyTime in
private theorem starRefinement_aux_nthFast :
    Fast (fun p : List ℕ × ℕ ↦ starRefinement_aux_nthLink p.1 p.2) := by
  unfold starRefinement_aux_nthLink
  apply foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun (_ : List ℕ) acc (_ : ℕ) ↦ starRefinement_aux_stepLink acc)
    (fast_fst : Fast (Prod.fst : List ℕ × ℕ → List ℕ))
    (fast_comp (g := Prod.snd) fast_range fast_snd) fast_fst
    (show Fast (fun p : (List ℕ × List ℕ) × ℕ ↦ starRefinement_aux_stepLink p.1.2) by
      unfold starRefinement_aux_stepLink; fun_prop)
    (growth := fun _ ↦ 0)
  · exact polyBounded (fast_const _ : Fast (fun _ : List ℕ × ℕ ↦ (0:ℕ)))
  · intro x acc i hi
    exact drop_le acc _

private theorem starRefinement_aux_nthNext (xs : List ℕ) (i : ℕ) :
    starRefinement_aux_nthLink xs (i+1) =
      starRefinement_aux_nthLink (starRefinement_aux_stepLink xs) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have aux (x : List ℕ) (j : ℕ) : starRefinement_aux_nthLink x (j+1) =
        starRefinement_aux_stepLink (starRefinement_aux_nthLink x j) := by
      simp [starRefinement_aux_nthLink,List.range_succ,List.foldl_append]
    rw [aux xs,ih,aux (starRefinement_aux_stepLink xs)]

private theorem starRefinement_aux_nthAt (ls : List StarRefinement.Link) (i : Fin ls.length) :
    ∃ zs, starRefinement_aux_nthLink (ls.flatMap (edgeData ∘ edge)) i.val =
      edgeData (edge (ls.get i)) ++ zs := by
  induction ls with
  | nil => exact Fin.elim0 i
  | cons l ls ih =>
    rw [List.flatMap_cons,Function.comp_apply]
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ i =>
      have step (ys : List ℕ) : starRefinement_aux_stepLink (edgeData (edge l) ++ ys) = ys := by
        have he : num (edgeData (edge l) ++ ys) 3 = l.keys.length := by
          simp [edgeData,edge,num,List.getD_eq_getElem?_getD]
        rw [starRefinement_aux_stepLink,he,show 4 + l.keys.length = (edgeData (edge l)).length by
          simp [edgeData,edge,LaminarTrees.Data.numbers]; omega,List.drop_left]
      rw [Fin.val_succ,starRefinement_aux_nthNext,step]
      exact ih i

theorem starRefinement_aux_lastBag (bs : List StarRefinement.Bag) (xs : List ℕ) :
    nth (bs.flatMap LaminarTrees.Data.bag ++ xs) bs.length = xs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,nth_step,advance_at,ih]

theorem starRefinement_aux_slice {xs ys : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx (xs i ++ ys i)))
    (hl : Seed.SP E (fun i ↦ .idx (xs i).length)) :
    Seed.SP E (fun i ↦ .list .idx (xs i)) ∧ Seed.SP E (fun i ↦ .list .idx (ys i)) := by
  refine ⟨hl.vec ?_,(h.graphRealization_aux_listDrop hl).congr fun _ ↦ by rw [List.drop_left]⟩
  intro D l hi
  refine ((h.pull l).graphRealization_aux_listAt hi (Seed.Run.zero D)).congr fun i ↦ ?_
  simp [List.getElem?_append_left i.2.isLt,i.2.isLt]

theorem starRefinement_aux_uncons {xs : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx ((n i + 1)::xs i))) :
    Seed.SP E (fun i ↦ .idx (n i)) ∧ Seed.SP E (fun i ↦ .list .idx (xs i)) :=
  ⟨((h.graphRealization_aux_listHead (Seed.Run.zero E)).sub (Seed.Run.one E)).congr
    fun _ ↦ by simp,h.graphRealization_aux_listTail⟩

theorem starRefinement_aux_unnums {xs : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx (LaminarTrees.Data.numbers (xs i)))) :
    Seed.SP E (fun i ↦ .list .idx (xs i)) := by
  have each := h.listMap (f := fun _ k ↦ k-1) (d := fun _ ↦ Value.idx)
    (fun D _ h ↦ h.sub (Seed.Run.one D))
  exact each.congr fun _ ↦ by simp [LaminarTrees.Data.numbers,Function.comp_def]

def starRefinement_aux_back (l : StarRefinement.Link) : Link :=
  ⟨l.id,l.left,l.right,l.keys⟩

private theorem starRefinement_aux_readLink {l : Ω → StarRefinement.Link} {ys : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx (edgeData (edge (l i)) ++ ys i))) :
    Seed.SP E (fun i ↦ starRefinement_aux_linkVal (starRefinement_aux_back (l i))) := by
  simp only [edgeData,edge,List.cons_append,List.nil_append] at h
  obtain ⟨hid,h⟩ := starRefinement_aux_uncons h
  obtain ⟨left,h⟩ := starRefinement_aux_uncons h
  obtain ⟨right,h⟩ := starRefinement_aux_uncons h
  obtain ⟨len,h⟩ := starRefinement_aux_uncons h
  have keys := (starRefinement_aux_slice h (len.congr fun _ ↦ by
    simp [LaminarTrees.Data.numbers])).1
  exact (hid.both (left.both right)).both (starRefinement_aux_unnums keys)

theorem starRefinement_aux_readLinks {ls : Ω → List StarRefinement.Link}
    (h : Seed.SP E (fun i ↦ .list .idx ((ls i).flatMap (edgeData ∘ edge))))
    (hl : Seed.SP E (fun i ↦ .idx (ls i).length)) :
    Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal ((ls i).map starRefinement_aux_back)) := by
  simp only [Value.list_map]
  refine hl.vec ?_
  intro D l hi
  choose ys hy using fun i : Steps (fun u ↦ (ls u).length) ↦ starRefinement_aux_nthAt (ls i.1) i.2
  apply starRefinement_aux_readLink (l := fun i ↦ (ls i.1).get i.2) (ys := ys)
  exact (starRefinement_aux_liftAt (f := fun p ↦ starRefinement_aux_nthLink p.1 p.2)
    starRefinement_aux_nthFast (h.pull l) hi).congr fun i ↦ by rw [hy]

open LaminarTrees.Data (entries table digit)
open private pack ternary_of_tu from GroupOptimization.TU.SignedFactorization

theorem starRefinement_aux_readMatrix {r : Ω → ℕ}
    {A : ∀ u, Matrix (Fin (r u)) (Fin (n u)) ℤ}
    (h1 : Seed.SP E (fun _ ↦ .rat 1))
    (hw : Seed.SP E (fun u ↦ .idx (n u)))
    (h : Seed.SP E (fun u ↦ .list .idx (blockData (table (A u))))) (ht : ∀ u, TU (A u)) :
    Seed.SP E (fun u ↦ .integerMatrix (A u)) := by
  have h₀ : Seed.SP E (fun _ ↦ .rat 0) := (h1.subQ h1).congr fun _ ↦ by simp
  have hneg : Seed.SP E (fun _ ↦ .rat (-1)) := (h₀.subQ h1).congr fun _ ↦ by simp
  obtain ⟨hr,hd⟩ := starRefinement_aux_uncons (n := r)
    (xs := fun i ↦ entries (table (A i))) h
  refine hr.vec ?_
  intro D l hi
  refine (hw.pull l).vec ?_
  intro F f hj
  let p := f.trans l
  have offset := ((hi.mul (hw.pull l)).pull f).add hj
  have field : Seed.SP F (fun i ↦ .idx (digit (pack (A i.1.1 i.1.2 i.2)))) := by
    refine ((hd.pull p).graphRealization_aux_listAt offset (Seed.Run.zero F)).congr fun i ↦ ?_
    have he := LaminarTrees.Input.get_entry (ternary_of_tu (ht i.1.1)) i.1.2 i.2
    rw [List.getD_eq_getElem?_getD] at he
    exact congrArg Value.idx he
  refine ((field.eq (Seed.Run.zero F)).ite (hneg.pull p)
    ((field.eq (Seed.Run.one F)).ite (h₀.pull p) (h1.pull p))).congr fun i ↦ ?_
  rcases ternary_of_tu (ht i.1.1) i.1.2 i.2 with e|e|e <;>
    norm_num [digit,pack,e]

theorem starRefinement_aux_augmented {b : Ω → StarRefinement.Bag} {ys : Ω → List ℕ}
    (h : Seed.SP E (fun i ↦ .list .idx (LaminarTrees.Data.bag (b i) ++ ys i))) :
    Seed.SP E (fun i ↦ .list .idx (augment [] (LaminarTrees.Data.bag (b i) ++ ys i))) :=
  starRefinement_aux_lift (f := augment []) (show Fast (augment []) by
    exact augment_fast (fast_const []) fast_id) h

open LaminarTrees.Data in
theorem starRefinement_aux_extra {v : ℕ} {b : StarRefinement.Bag}
    (G : Polyhedra.Digraph v b.edges) (ys : List ℕ) (s : Bool)
    (he : b.rep = if s then .cographic v G else .graphic v G) :
    augment [] (bag b ++ ys) =
      blockData (if s then table (LaminarTrees.tensionBlock G).matrix else table G.incidence) := by
  unfold augment
  rw [id_at,size_at,body_at]
  change (if (payload b.rep ++ ys).getD 0 0 = 3 then numbers (lookup _ b.id)
    else blockData (if (payload b.rep ++ ys).getD 0 0 = 1
      then arcData b.edges (payload b.rep ++ ys) else tension (arcData b.edges (payload b.rep ++ ys)))) = _
  cases s <;> simp only [he,Bool.false_eq_true,↓reduceIte,payload]
  · rw [ite_eq_right (by simp [graphData,List.getD_eq_getElem?_getD]),ite_eq_left (by rfl),arcData_eq]
  · rw [ite_eq_right (by simp [graphData,List.getD_eq_getElem?_getD]),
      ite_eq_right (by simp [graphData,List.getD_eq_getElem?_getD]),arcData_eq,tension_eq]

end StarFields

section StarSigns

open private label_at_end from GroupOptimization.TU.StarRefinement

def starRefinement_aux_at (S : SignedTree) (id a : ℕ) : Prop :=
  ∃ b ∈ S.bags, b.id = id ∧ ∃ i, b.label i = a ∧ b.neg i

/-- The carrier of a virtual slot may have moved. The ordered ends of the old
edge determine which of the two original sign bits to use. -/
def starRefinement_aux_sign (O : SignedTree) (ls : List StarRefinement.Link)
    (ids : List ℕ) (a : ℕ) : Prop :=
  ∃ l ∈ ls, a ∈ l.keys ∧ ∃ k ∈ O.links, k.id = l.id ∧
    ((l.left ∈ ids ∧ starRefinement_aux_at O k.left a) ∨
     (l.right ∈ ids ∧ starRefinement_aux_at O k.right a))

def starRefinement_aux_neg (O : SignedTree) (T : StarRefinement.SumTree)
    (b : StarRefinement.Bag) (i : Fin b.edges) : Bool :=
  b.neg i ^^ decide (starRefinement_aux_sign O T.links [b.id] (b.label i))

variable {O : SignedTree} {T U : StarRefinement.SumTree} {n : ℕ}

private theorem starRefinement_aux_at_iff (ho : O.Labelled n)
    {b : Bag} (hb : b ∈ O.bags) (i : Fin b.cols) :
    starRefinement_aux_at O b.id (b.label i) ↔ b.neg i := by
  refine ⟨?_, fun h ↦ ⟨b,hb,rfl,i,rfl,h⟩⟩
  rintro ⟨c,hc,eq,j,he,hj⟩
  obtain rfl : c = b := List.inj_on_of_nodup_map ho.2.1 hc hb eq
  obtain rfl : j = i := (ho.2.2.2.2.2.1 c hc).1 he
  exact hj

private theorem starRefinement_aux_neg_init (ho : O.Labelled n) {b : Bag} (hb : b ∈ O.bags) :
    starRefinement_aux_neg O (starRefinement_aux_tree O) (starRefinement_aux_bag b) = b.neg := by
  funext i
  apply Bool.eq_iff_iff.mpr
  change (false ^^ decide (starRefinement_aux_sign O _ [b.id] (b.label i))) = true ↔ _
  rw [Bool.false_xor,decide_eq_true_iff,← starRefinement_aux_at_iff ho hb i]
  constructor
  · rintro ⟨l,hl,_,k,hk,he,h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain rfl : k = j := List.inj_on_of_nodup_map ho.2.2.1 hk hj he
    simp only [starRefinement_aux_link,List.mem_singleton] at h
    rcases h with ⟨e,h⟩|⟨e,h⟩ <;> rwa [e] at h
  · intro h
    have hv : n ≤ b.label i := le_of_not_gt fun e ↦ by
      have hh := (starRefinement_aux_at_iff ho hb i).mp h
      rw [(ho.2.2.2.2.2.1 b hb).2 i e] at hh
      contradiction
    obtain ⟨l,hl,hb',ha⟩ := (ho.2.2.2.2.2.2.2.2.2 b hb _ hv).mp ⟨i,rfl⟩
    refine ⟨starRefinement_aux_link l,List.mem_map_of_mem hl,ha,l,hl,rfl,?_⟩
    rcases hb' with he|he
    · exact Or.inl ⟨List.mem_singleton.mpr he,he.symm ▸ h⟩
    · exact Or.inr ⟨List.mem_singleton.mpr he,he.symm ▸ h⟩

def starRefinement_aux_oneEnd (O : SignedTree) (ls : List StarRefinement.Link)
    (ids : List ℕ) : Prop :=
  ∀ l ∈ ls, l.id ∈ O.links.map Link.id → ¬(l.left ∈ ids ∧ l.right ∈ ids)

theorem starRefinement_aux_sameSide {b : StarRefinement.Bag} {ids : List ℕ}
    (ht : T.labelling n) (hb : b ∈ T.bags) (hid : b.id ∈ ids)
    (only : starRefinement_aux_oneEnd O T.links ids) (i : Fin b.edges) :
    starRefinement_aux_sign O T.links [b.id] (b.label i) ↔
      starRefinement_aux_sign O T.links ids (b.label i) := by
  constructor
  · rintro ⟨l,hl,ha,k,hk,he,h⟩
    refine ⟨l,hl,ha,k,hk,he,?_⟩
    simp only [List.mem_singleton] at h
    rcases h with ⟨e,h⟩|⟨e,h⟩
    · exact .inl ⟨e.symm ▸ hid,h⟩
    · exact .inr ⟨e.symm ▸ hid,h⟩
  · rintro ⟨l,hl,ha,k,hk,he,h⟩
    have ends := label_at_end ht hb hl ha (show b.label i ∈ b.labels from ⟨i,rfl⟩)
    have on := only l hl (List.mem_map.mpr ⟨_,hk,he⟩)
    refine ⟨l,hl,ha,k,hk,he,?_⟩
    simp only [List.mem_singleton]
    unfold StarRefinement.Link.incident at ends
    grind

variable {Ω : Type} {E : Env Ω} {S : Ω → SignedTree} {id a : Ω → ℕ}

theorem starRefinement_aux_anyList {α : Type} {e : α → Value} {xs : Ω → List α}
    {P : Ω → α → Prop} [∀ i, DecidablePred (P i)]
    (h : Seed.SP E (fun i ↦ .list e (xs i)))
    (body : ∀ D : Env (Steps fun i ↦ (xs i).length), Seed.Lift D E Sigma.fst →
      Seed.SP D (fun i ↦ e ((xs i.1).get i.2)) →
      Seed.SP D (fun i ↦ .bit (decide (P i.1 ((xs i.1).get i.2))))) :
    Seed.SP E (fun i ↦ .bit (decide (∃ x ∈ xs i, P i x))) := by
  refine (h.len.any (R := fun i j ↦ P i ((xs i).get j)) (fun D l hi ↦
    body D l ((h.pull l).listGet (i := fun i ↦ i.2) hi))).iff fun i ↦ ?_
  exact ⟨fun ⟨j,hj⟩ ↦ ⟨_,List.get_mem _ j,hj⟩,fun ⟨x,hx,hp⟩ ↦ by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨j,hp⟩⟩

private theorem starRefinement_aux_atCode {b : Ω → List Bag}
    (h : Seed.SP E (fun i ↦ .list Bag.encode (b i)))
    (hid : Seed.SP E (fun i ↦ .idx (id i))) (ha : Seed.SP E (fun i ↦ .idx (a i))) :
    Seed.SP E (fun i ↦ .bit (decide (∃ t ∈ b i, t.id = id i ∧
      ∃ j, t.label j = a i ∧ t.neg j))) := by
  refine starRefinement_aux_anyList (P := fun i t ↦ t.id = id i ∧ ∃ j, t.label j = a i ∧ t.neg j) h ?_
  intro D l hb
  refine (hb.fst.fst.eq (hid.pull l)).conj (Q := fun _ _ ↦ True) ?_
  refine hb.snd.fst.len.any ?_
  intro F f hj
  have slot := (hb.snd.fst.pull f).get (i := fun i ↦ i.2) hj
  exact (slot.fst.eq (ha.pull (f.trans l))).conj slot.snd.holds

private theorem starRefinement_aux_sideCode {k : Ω → StarRefinement.Link}
    (hb : Seed.SP E (fun i ↦ .list Bag.encode (S i).bags))
    (hl : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal (S i).links))
    (hk : Seed.SP E (fun i ↦ starRefinement_aux_linkVal (starRefinement_aux_back (k i))))
    (hid : Seed.SP E (fun i ↦ .idx (id i))) (ha : Seed.SP E (fun i ↦ .idx (a i))) :
    Seed.SP E (fun i ↦ .bit (decide (a i ∈ (k i).keys ∧ ∃ j ∈ (S i).links, j.id = (k i).id ∧
      (((k i).left ∈ [id i] ∧ starRefinement_aux_at (S i) j.left (a i)) ∨
       ((k i).right ∈ [id i] ∧ starRefinement_aux_at (S i) j.right (a i)))))) := by
  have keys : Seed.SP E (fun i ↦ .list .idx (k i).keys) := hk.snd
  have hmem := starRefinement_aux_anyList (P := fun i j ↦ j = a i) keys
    (fun D l hj ↦ hj.eq (ha.pull l))
  refine (hmem.iff (B := fun i ↦ a i ∈ (k i).keys) (fun _ ↦ by simp)).conj (Q := fun _ _ ↦ True) ?_
  refine starRefinement_aux_anyList (P := fun i j ↦ j.id = (k i).id ∧
    (((k i).left ∈ [id i] ∧ starRefinement_aux_at (S i) j.left (a i)) ∨
     ((k i).right ∈ [id i] ∧ starRefinement_aux_at (S i) j.right (a i)))) hl ?_
  intro D l hj
  have left := (hk.fst.snd.fst.eq hid).pull l
  have right := (hk.fst.snd.snd.eq hid).pull l
  have L := starRefinement_aux_atCode (hb.pull l) hj.fst.snd.fst (ha.pull l)
  have R := starRefinement_aux_atCode (hb.pull l) hj.fst.snd.snd (ha.pull l)
  refine (hj.fst.fst.eq (hk.fst.fst.pull l)).conj (((left.conj L).disj (right.conj R)).iff ?_)
  intro i
  simp only [List.mem_singleton,starRefinement_aux_at]
  rfl

theorem starRefinement_aux_signCode {ls : Ω → List StarRefinement.Link}
    (hb : Seed.SP E (fun i ↦ .list Bag.encode (S i).bags))
    (hl : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal (S i).links))
    (hk : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal
      ((ls i).map starRefinement_aux_back)))
    (hid : Seed.SP E (fun i ↦ .idx (id i))) (ha : Seed.SP E (fun i ↦ .idx (a i))) :
    Seed.SP E (fun i ↦ .bit (decide (starRefinement_aux_sign (S i) (ls i) [id i] (a i)))) := by
  simp only [Value.list_map] at hk
  let P (i : Ω) (k : StarRefinement.Link) := a i ∈ k.keys ∧ ∃ j ∈ (S i).links, j.id = k.id ∧
    ((k.left ∈ [id i] ∧ starRefinement_aux_at (S i) j.left (a i)) ∨
      (k.right ∈ [id i] ∧ starRefinement_aux_at (S i) j.right (a i)))
  refine (starRefinement_aux_anyList (xs := ls) (e := starRefinement_aux_linkVal ∘ starRefinement_aux_back)
    (P := P) hk ?_).congr fun i ↦ by simp [starRefinement_aux_sign,P]
  unfold P
  intro D l hj
  exact starRefinement_aux_sideCode (E := D) (id := fun i ↦ id i.1) (a := fun i ↦ a i.1) (k := fun i ↦ (ls i.1).get i.2) (S := fun i ↦ S i.1)
    (hb.pull l) (hl.pull l) hj (hid.pull l) (ha.pull l)

end StarSigns

section StarDisplay

open StarRefinement (Display)
open LaminarTrees.Data (bag)
open IntegerTape (idArray)

private theorem starRefinement_aux_array {v e : ℕ} {a b : Fin e → Fin v}
    (h : idArray a = idArray b) : a = b := by
  have f := List.ofFn_injective h
  exact funext fun i ↦ Fin.ext (Nat.cast_injective (R := ℚ) (congrFun f i))

private theorem starRefinement_aux_graph {v e : ℕ} {G H : Polyhedra.Digraph v e}
    (h : idArray G.tail ++ idArray G.head = idArray H.tail ++ idArray H.head) :
    G = H := by
  obtain ⟨a,b⟩ := List.append_inj h (by simp [idArray])
  have ht := starRefinement_aux_array a
  have hh := starRefinement_aux_array b
  cases G
  cases H
  congr

def starRefinement_aux_payload {e : ℕ} (d : Display e) : List ℚ :=
  match d with
  | .graphic v G => 0 :: v :: (idArray G.tail ++ idArray G.head)
  | .cographic v G => 1 :: v :: (idArray G.tail ++ idArray G.head)
  | .matrix r A => 2 :: r :: RationalSolve.rowMajor (overQ A)

private theorem starRefinement_aux_display_inj {e : ℕ} :
    Function.Injective (starRefinement_aux_payload (e := e)) := by
  intro a b he
  cases a <;> cases b <;> simp only [starRefinement_aux_payload,List.cons.injEq] at he
  all_goals norm_num at he
  · obtain ⟨rfl,h⟩ := he
    rw [starRefinement_aux_graph h]
  · obtain ⟨rfl,h⟩ := he
    rw [starRefinement_aux_graph h]
  · rename_i r A s B
    obtain ⟨rfl,h⟩ := he
    have ab : A = B := by
      ext i j
      have hc := RationalSolve.rowMajor_at (overQ A) i j
      rw [h,RationalSolve.rowMajor_at] at hc
      exact Int.cast_injective (α := ℚ) hc.symm
    rw [ab]

private theorem starRefinement_aux_encode_eq (b : StarRefinement.Bag) :
    b.encode = (b.id : ℚ) :: (b.edges : ℚ) ::
      (List.ofFn (fun j ↦ (b.label j : ℚ)) ++
       (List.ofFn (fun j ↦ if b.neg j then (1 : ℚ) else 0) ++ starRefinement_aux_payload b.rep)) := by
  unfold StarRefinement.Bag.encode
  cases b.rep <;> simp [starRefinement_aux_payload,overQ]

private theorem starRefinement_aux_encode_inj :
    Function.Injective StarRefinement.Bag.encode := by
  rintro ⟨a,m,A,l,p⟩ ⟨b,n,B,t,q⟩ h
  simp only [starRefinement_aux_encode_eq,List.cons.injEq,Nat.cast_inj] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain ⟨lab,h⟩ := List.append_inj h (by simp)
  obtain ⟨neg,rep⟩ := List.append_inj h (by simp)
  have e : l = t := funext fun i ↦ Nat.cast_injective (R := ℚ) (congrFun (List.ofFn_injective lab) i)
  have f : p = q := by
    funext i
    have k : (if p i then (1 : ℚ) else 0) = (if q i then 1 else 0) :=
      congrFun (List.ofFn_injective neg) i
    cases hp : p i <;> cases hq : q i <;> simp_all only [Bool.false_eq_true,↓reduceIte,
      zero_ne_one,one_ne_zero]
  rw [e,f,starRefinement_aux_display_inj rep]

theorem starRefinement_aux_raw_inj {b c : StarRefinement.Bag}
    (hb : ∀ r (A : Matrix (Fin r) (Fin b.edges) ℤ), b.rep = .matrix r A → TU A)
    (hc : ∀ r (A : Matrix (Fin r) (Fin c.edges) ℤ), c.rep = .matrix r A → TU A) :
    bag b = bag c ↔ b = c := by
  refine ⟨fun he ↦ starRefinement_aux_encode_inj ?_,fun h ↦ h ▸ rfl⟩
  rw [← LaminarTrees.Data.bag_eq b hb,← LaminarTrees.Data.bag_eq c hc,he]

structure starRefinement_aux_data (e : ℕ) where
  r : ℕ
  A : Matrix (Fin r) (Fin e) ℤ
  kind : Kind e

def starRefinement_aux_keep (S : SignedTree) (b : StarRefinement.Bag) :=
  ∃ a ∈ S.bags, starRefinement_aux_bag a = b

def starRefinement_aux_copy (a : Bag) : starRefinement_aux_data a.cols :=
  ⟨a.rows,a.A,a.kind⟩

def starRefinement_aux_generate {e : ℕ} (rep : Display e) : starRefinement_aux_data e :=
  match rep with
  | .graphic v G => ⟨v,G.incidence,.graphic v G⟩
  | .cographic v G =>
    ⟨_,(LaminarTrees.tensionBlock G).matrix,.cographic v G⟩
  | .matrix r A => ⟨r,A,.graphic 1 ⟨fun _ ↦ 0,fun _ ↦ 0⟩⟩

def starRefinement_aux_dataOf (S : SignedTree) (b : StarRefinement.Bag) :
    starRefinement_aux_data b.edges :=
  if h : starRefinement_aux_keep S b then
    let a := Classical.choose h
    let eq : starRefinement_aux_bag a = b := (Classical.choose_spec h).2
    eq ▸ (show starRefinement_aux_data (starRefinement_aux_bag a).edges from starRefinement_aux_copy a)
  else starRefinement_aux_generate b.rep

def starRefinement_aux_materialize (S : SignedTree) (T : StarRefinement.SumTree)
    (b : StarRefinement.Bag) : Bag :=
  let d := starRefinement_aux_dataOf S b
  ⟨b.id,b.edges,d.r,d.A,d.kind,b.label,starRefinement_aux_neg S T b⟩

def starRefinement_aux_out (S : SignedTree) (T : StarRefinement.SumTree) : SignedTree :=
  ⟨T.bags.map (starRefinement_aux_materialize S T),T.links.map starRefinement_aux_back⟩

theorem starRefinement_aux_data_init {n : ℕ} {S : SignedTree} (hs : S.Labelled n)
    {b : Bag} (hb : b ∈ S.bags) :
    starRefinement_aux_dataOf S (starRefinement_aux_bag b) = starRefinement_aux_copy b := by
  have h : starRefinement_aux_keep S (starRefinement_aux_bag b) := ⟨b,hb,rfl⟩
  unfold starRefinement_aux_dataOf
  rw [dite_eq_left h]
  have eq := (Classical.choose_spec h).2
  have same : Classical.choose h = b := List.inj_on_of_nodup_map hs.2.1
    (Classical.choose_spec h).1 hb (congrArg StarRefinement.Bag.id eq)
  have aux (a : Bag) (e : starRefinement_aux_bag a = starRefinement_aux_bag b) (ha : a = b) :
      (e ▸ (show starRefinement_aux_data (starRefinement_aux_bag a).edges from starRefinement_aux_copy a) :
        starRefinement_aux_data (starRefinement_aux_bag b).edges) = starRefinement_aux_copy b := by
    subst a
    rfl
  exact aux _ eq same

theorem starRefinement_aux_out_init {n : ℕ} {S : SignedTree} (hs : S.Labelled n) :
    starRefinement_aux_out S (starRefinement_aux_tree S) = S := by
  have bags : ((starRefinement_aux_tree S).bags.map
      (starRefinement_aux_materialize S (starRefinement_aux_tree S))) = S.bags := by
    change (S.bags.map starRefinement_aux_bag).map _ = _
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id S.bags)
    intro b hb
    rw [Function.comp_apply,starRefinement_aux_materialize,starRefinement_aux_data_init hs hb,
      starRefinement_aux_neg_init hs hb]
    rfl
  unfold starRefinement_aux_out
  rw [bags]
  have links : (starRefinement_aux_tree S).links.map starRefinement_aux_back = S.links := by
    change (S.links.map starRefinement_aux_link).map _ = _
    rw [List.map_map]
    exact List.map_id _
  rw [links]

end StarDisplay
end GroupOptimization.DeltaModularIP
end

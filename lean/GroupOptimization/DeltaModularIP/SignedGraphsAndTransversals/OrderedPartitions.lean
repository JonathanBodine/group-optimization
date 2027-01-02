import GroupOptimization.DeltaModularIP.OrderedPartitions
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace orderedPartitions_aux_schedule

open OrderedPartitions Finset
open private OrderedPartitions.leavesOfTheTree_aux_many OrderedPartitions.leavesOfTheTree_aux_cell
  OrderedPartitions.leavesOfTheTree_aux_divide OrderedPartitions.emptyingALeaf_aux_comb
  OrderedPartitions.halvingAPart_aux_sum OrderedPartitions.radiiWithFewCrossings_aux_le
  from GroupOptimization.DeltaModularIP.OrderedPartitions

variable {n m : ℕ} {Γ : OrderedPartitions.Network Unit n m} {c : ℕ+}

private abbrev Cell (n : ℕ) := Finset (Fin n)

private def good (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (l : List (Fin m))
    (X : Cell n) := crossings Γ l X ≤ cD c + 5 * cK c

private def path (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (l : List (Fin m))
    (states : List (Cell n)) :=
  Relation.ReflTransGen (fun X Y ↦ X ∈ states ∧ Y ∈ states ∧ Y ⊂ X ∧
    good Γ c l X ∧ ∃ v, Center Γ (X \ Y) v)

private def complete (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (states : List (Cell n)) :=
  (∀ X, CNSet Γ c X → X ∈ states) ∧
    ∀ C : Chain n, C.Admissible Γ c → C.Valid Γ ∧ C.stages ⊆ states

variable {states : List (Cell n)} {arcs : List (Fin m)}

private lemma remove (X Y Z : Cell n) : (X \ Y) \ Z = X \ (Y ∪ Z) := by
  ext
  simp only [mem_sdiff,mem_union]
  tauto

private lemma dropPieces (S : Cell n) (ps : List (Cell n × Fin n)) :
    ps.foldl (fun X p ↦ X \ p.1) S = S \ emitted (ps.map Prod.fst) := by
  have fold (X Y : Cell n) (l : List (Cell n)) :
      l.foldl (· \ ·) (X \ Y) = X \ l.foldl (· ∪ ·) Y := by
    induction l generalizing Y with
    | nil => rfl
    | cons p l ih => rw [List.foldl_cons,List.foldl_cons,remove]; exact ih _
  rw [emitted,← fold S ∅,sdiff_empty,List.foldl_map]

private lemma segment (ps : List (Cell n × Fin n)) (X : Cell n)
    (listed : ps.scanl (fun X p ↦ X \ p.1) X ⊆ states)
    (decreasing : (ps.scanl (fun X p ↦ X \ p.1) X).Pairwise (fun A B ↦ B ⊂ A))
    (centers : ∀ p ∈ ps, Center Γ p.1 p.2)
    (small : ∀ p, List.IsPrefix p ps → good Γ c arcs (p.foldl (fun X a ↦ X \ a.1) X)) :
    path Γ c arcs states X (ps.foldl (fun X p ↦ X \ p.1) X) := by
  induction ps generalizing X with
  | nil => exact .refl
  | cons p ps ih =>
    rw [List.scanl_cons] at listed decreasing
    obtain ⟨desc,rest⟩ := List.pairwise_cons.mp decreasing
    have mem : X \ p.1 ∈ ps.scanl (fun X p ↦ X \ p.1) (X \ p.1) := by cases ps <;> simp
    refine Relation.ReflTransGen.head ⟨listed List.mem_cons_self,listed (List.mem_cons_of_mem _ mem),
      desc _ mem,small [] (by simp),p.2,?_,?_⟩
      (ih _ (fun _ h ↦ listed (List.mem_cons_of_mem _ h)) rest
        (fun q h ↦ centers q (List.mem_cons_of_mem _ h))
        (fun q h ↦ small (p::q) (by obtain ⟨t,rfl⟩ := h; exact ⟨t,rfl⟩)))
    · exact sdiff_nonempty.mpr (desc _ mem).2
    intro x hx
    exact (centers p List.mem_cons_self).2 x
      (by simp only [mem_sdiff] at hx; tauto)

private lemma schedulePath (all : complete Γ c states) (X later : Cell n) (moves : List (Move n))
    (sched : ScheduleSegment Γ c later X moves)
    (few : ∀ l, List.IsPrefix l (moves.flatMap Move.events) → good Γ c arcs (X \ emitted l)) :
    path Γ c arcs states X later := by
  induction moves generalizing X with
  | nil =>
    rw [ScheduleSegment] at sched
    rw [sched.1]
    exact .refl
  | cons R moves ih =>
    let C : Chain n := ⟨R.S ∪ later,R.S' ∪ later,R.Y,R.c⟩
    rw [ScheduleSegment] at sched
    obtain ⟨eq,adm,_,events,rest⟩ := sched
    subst X
    obtain ⟨⟨last,centers,dec⟩,listed⟩ := all.2 C adm
    rw [Chain.stages,List.getLast?_scanl,Option.some.injEq] at last
    have start : path Γ c arcs states C.S C.S' := by
      rw [← last]
      refine segment C.pieces C.S listed dec centers fun l sub ↦ ?_
      rw [dropPieces]
      apply few
      rw [List.flatMap_cons,events]
      exact (sub.map _).trans (List.prefix_append ..)
    refine Relation.ReflTransGen.trans start (ih C.S' rest fun l sub ↦ ?_)
    have h := few (R.events ++ l) (by rw [List.flatMap_cons]; obtain ⟨t,h⟩ := sub; exact ⟨t,by rw [List.append_assoc,h]⟩)
    rw [events] at h
    rw [← last,dropPieces]
    have join (l r : List (Cell n)) : emitted (l ++ r) = emitted l ∪ emitted r := by
      have aux (s : Cell n) : r.foldl (· ∪ ·) s = s ∪ emitted r := by
        suffices ∀ t, r.foldl (· ∪ ·) (s ∪ t) = s ∪ r.foldl (· ∪ ·) t by
          simpa [emitted] using this ∅
        induction r with
        | nil => simp
        | cons x r step => intro t; simp only [List.foldl_cons,union_assoc]; exact step _
      exact (List.foldl_append ..).trans (aux _)
    rw [join] at h
    rw [remove]
    exact h

private lemma chunk (Γ : OrderedPartitions.Network Unit n m) (l : List (Fin m))
    (b : ℚ) (hb : 0 ≤ b) :
    ∃ p w, l = p ++ w ∧ (p.map Γ.ℓ).sum ≤ b ∧
      ∀ e ∈ w.head?, b < (p.map Γ.ℓ).sum + Γ.ℓ e := by
  induction l generalizing b with
  | nil => exact ⟨[],[],rfl,by simpa,by simp⟩
  | cons e l ih =>
    by_cases h : Γ.ℓ e ≤ b
    · obtain ⟨p,w,eq,short,mx⟩ := ih _ (sub_nonneg.mpr h)
      refine ⟨e::p,w,by simp [eq],by simp; linarith,fun a ha ↦ ?_⟩
      simp only [List.map_cons,List.sum_cons]
      linarith [mx a ha]
    exact ⟨[],e::l,rfl,by simpa,by simpa using lt_of_not_ge h⟩

private lemma splitWalk (Γ : OrderedPartitions.Network Unit n m) (l : List (Fin m))
    (b : ℚ) : ∃ L, Divides Γ b l L := by
  match l with
  | [] => exact ⟨[],.nil⟩
  | e::l =>
    by_cases h : b < Γ.ℓ e
    · obtain ⟨L,r⟩ := splitWalk Γ l b
      exact ⟨L,.delete h r⟩
    obtain ⟨p,w,eq,short,mx⟩ := chunk Γ l _ (sub_nonneg.mpr (not_lt.mp h))
    have len : w.length < (e::l).length := by simp [eq]
    obtain ⟨L,r⟩ := splitWalk Γ w b
    rw [eq]
    refine ⟨(e::p)::L,.keep (p := e::p) (by simp) ?_ ?_ r⟩
    · simp only [List.map_cons,List.sum_cons]; linarith
    intro a ha
    simp only [List.map_cons,List.sum_cons]
    linarith [mx a ha]
termination_by l.length

private lemma splitting {α : Type} (Γ : OrderedPartitions.Network Unit n m)
    (f : α → List (Fin m)) (b : ℚ) (L : List α) :
    ∃ M, List.Forall₂ (fun x p ↦ Divides Γ b (f x) p) L M := by
  induction L with
  | nil => exact ⟨[],.nil⟩
  | cons W L ih =>
    obtain ⟨M,r⟩ := ih
    obtain ⟨p,hp⟩ := splitWalk Γ (f W) b
    exact ⟨p::M,.cons hp r⟩

private lemma opening (W : Walk Γ.D) (h : W.verts.Nodup ∨
    (W.finish = W.start ∧ W.arcs ≠ [] ∧ (W.arcs.map Γ.D.tail).Nodup)) :
    ∃ O : Opened Γ, Opened.Opens W O := by
  rcases h with nd|⟨closed,ne,nd⟩
  · exact ⟨⟨⟨W,nd⟩,none⟩,rfl⟩
  let p := W.arcs.dropLast
  let e := W.arcs.getLast ne
  have eq : W.arcs = p ++ [e] := (List.dropLast_append_getLast ne).symm
  have follow := W.follows
  rw [eq] at follow nd
  obtain ⟨x,hx,he⟩ := (follows_append ..).mp follow
  have tail : Γ.D.tail e = x := he.1
  rw [List.map_append,List.map_singleton,tail,follows_vertices hx] at nd
  exact ⟨⟨⟨⟨_,_,_,hx⟩,nd⟩,some e⟩,closed,eq.symm ▸ List.IsRotated.refl W.arcs⟩

private lemma openAll (L : List (Walk Γ.D)) (short : ShortList Γ c L) :
    ∃ O : List (Opened Γ), List.Forall₂ Opened.Opens L O := by
  have h := short.2.2
  clear short
  induction L with
  | nil => exact ⟨[],.nil⟩
  | cons W L ih =>
    obtain ⟨o,ho⟩ := opening W (h W List.mem_cons_self)
    obtain ⟨O,hO⟩ := ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
    exact ⟨o::O,.cons ho hO⟩

private lemma subpath (P : ArcPath Γ.D) (p : List (Fin m)) (sub : List.IsInfix p P.arcs) :
    ∃ Q : ArcPath Γ.D, Q.arcs = p := by
  obtain ⟨s,t,he⟩ := sub
  have h := P.follows
  rw [← he] at h
  obtain ⟨y,h,_⟩ := (follows_append _ _).mp h
  obtain ⟨x,hx,hp⟩ := (follows_append _ _).mp h
  have keep : (x :: p.map Γ.D.head).Sublist P.toWalk.verts := by
    rw [Walk.verts,← he,List.map_append,List.map_append,← List.cons_append,
      ← List.cons_append,← follows_vertices hx,List.append_assoc (s.map Γ.D.tail) [x],List.singleton_append]
    exact (List.sublist_append_right ..).trans (List.sublist_append_left ..)
  exact ⟨⟨⟨_,_,_,hp⟩,P.simple.sublist keep⟩,rfl⟩

private lemma portions (L : Leaf Γ c) (F : List (ArcPath Γ.D)) (frag : L.Fragments F) :
    ∃ k, ∃ P : Portions Γ c k, P.leaf = L ∧ P.fragments = F := by
  obtain ⟨M,h⟩ := splitting Γ (fun P : ArcPath Γ.D ↦ P.arcs) (a c / 2) F
  have pos : 0 ≤ a c / 2 := by unfold a; positivity
  have all (i : Fin M.flatten.length) : ∃ P : ArcPath Γ.D, P.arcs = M.flatten.get i := by
    obtain ⟨P,_,sub,_⟩ := (OrderedPartitions.leavesOfTheTree_aux_many _ pos h).2.2 _ (M.flatten.get_mem i)
    exact subpath P _ sub
  choose P eq using all
  refine ⟨_,⟨L,F,frag,P,M,h,?_⟩,rfl,rfl⟩
  simp only [eq,List.ofFn_get,List.Perm.refl]

private lemma leafCount (L : Leaf Γ c) (later U : Cell n)
    (hc : Combination L.balls later) (dis : Disjoint later L.T) (sub : U ⊆ L.T) :
    let X := (L.T ∪ later) \ U
    let keep := L.opened.flatMap fun W ↦
      W.path.arcs.filter fun e ↦ decide (Inside Γ L.T e ∧ ¬ L.Skip e)
    crossings Γ (L.walks.flatMap Walk.arcs) X ≤
      L.disregarded.length + crossings Γ keep U := by
  intro X keep
  have one (e) (h : Crosses Γ X e) (ok : ¬ L.Skip e) :
      Inside Γ L.T e ∧ Crosses Γ U e := by
    have eq (B) (hb : B ∈ L.balls) : Γ.D.tail e ∈ B ↔ Γ.D.head e ∈ B := by
      by_contra hn
      exact ok (Or.inr ⟨B,hb,by unfold Crosses Enters; tauto⟩)
    have ht := (OrderedPartitions.leavesOfTheTree_aux_cell L.branch).2.2.2 _ _ (by simp) eq
    have hl := (OrderedPartitions.emptyingALeaf_aux_comb ..).mp hc _ _ eq
    have dn (x) (hx : x ∈ later) : x ∉ L.T := disjoint_left.mp dis hx
    simp only [X,Crosses,Enters,mem_sdiff,mem_union,Inside] at h ⊢
    have := @sub (Γ.D.tail e)
    have := @sub (Γ.D.head e)
    specialize dn (Γ.D.tail e)
    tauto
  have paths (l : List (Fin m)) : crossings Γ l X ≤
      (l.filter fun e ↦ decide (L.Skip e)).length +
      crossings Γ (l.filter fun e ↦ decide (Inside Γ L.T e ∧ ¬ L.Skip e)) U := by
    induction l with
    | nil => simp [crossings]
    | cons e l ih =>
      unfold crossings at *
      simp at ih
      by_cases skip : L.Skip e
      · by_cases hit : Crosses Γ X e <;> simp [skip,hit] <;> omega
      by_cases hit : Crosses Γ X e
      · obtain ⟨inside,cross⟩ := one e hit skip
        simp [skip,hit,inside,cross]; omega
      by_cases inside : Inside Γ L.T e <;> by_cases cross : Crosses Γ U e <;>
        simp [skip,hit,inside,cross] <;> omega
  have opening := L.opening
  unfold keep Leaf.disregarded
  generalize L.walks = ws, L.opened = os at opening ⊢
  induction opening with
  | nil => simp [crossings]
  | @cons W O ws os op rest ih =>
    have count : crossings Γ W.arcs X ≤ O.closing.toList.length +
        crossings Γ O.path.arcs X := by
      unfold Opened.Opens at op
      split at op
      · subst W; simp [*]
      rename_i e he
      unfold crossings
      rw [(op.2.perm.filter _).length_eq,List.filter_append,List.length_append,he]
      simp only [Option.toList_some,List.length_singleton]
      have : ([e].filter fun a ↦ decide (Crosses Γ X a)).length ≤ 1 := List.length_filter_le ..
      omega
    have h := paths O.path.arcs
    simp only [crossings,List.flatMap_cons,List.filter_append,List.length_append] at ih count h ⊢
    omega

open private OrderedPartitions.emptyingALeaf_aux_run OrderedPartitions.oneStep_aux_emitted
  from GroupOptimization.DeltaModularIP.OrderedPartitions

private lemma leafPath (all : complete Γ c states) (L : Leaf Γ c) (later : Cell n)
    (dis : Disjoint later L.T) (hc : Combination L.balls later) :
    path Γ c (L.walks.flatMap Walk.arcs) states (L.T ∪ later) later := by
  obtain ⟨bound,F,frag,_⟩ := leavesOfTheTree L
  obtain ⟨k,P,rfl,rfl⟩ := portions L F frag
  obtain ⟨⟨moves,ω,run,done⟩,valid⟩ := emptyingALeaf P
  obtain ⟨_,_,closed,few⟩ := valid _ _ _ run
  apply schedulePath all _ _ _ ((closed done).2 _ dis hc)
  intro l sub
  have pref : List.IsPrefix l ((first P :: moves).flatMap Move.events) := by
    have eq : (schedule P moves).flatMap Move.events = (first P :: moves).flatMap Move.events := by
      unfold schedule
      split
      · rename_i he
        simp [Move.events,first,emissions,← he]
      rfl
    rwa [← eq]
  have incl : emitted l ⊆ P.leaf.T := by
    intro x hx
    rw [← (OrderedPartitions.emptyingALeaf_aux_run run).2.2.2,OrderedPartitions.oneStep_aux_emitted]
    obtain ⟨S,hS,hx⟩ := (OrderedPartitions.oneStep_aux_emitted ..).mp hx
    exact ⟨S,pref.subset hS,hx⟩
  have bd := few _ pref
  unfold crossings at bd
  rw [(frag.2.2.1.filter _).length_eq] at bd
  exact (leafCount _ later _ hc dis incl).trans (Nat.add_le_add bound bd)

private lemma median (Γ : OrderedPartitions.Network Unit n m) (π : List (Fin m)) (ne : π ≠ []) :
    ∃ l e r, Median Γ π l e r := by
  have cut (z : List (Fin m)) (hne : z ≠ []) (a : ℚ) (lo : 0 ≤ a) (hi : a ≤ (z.map Γ.ℓ).sum) :
      ∃ l e r, z = l ++ e :: r ∧ (l.map Γ.ℓ).sum ≤ a ∧ a ≤ (l.map Γ.ℓ).sum + Γ.ℓ e := by
    induction z generalizing a with
    | nil => contradiction
    | cons e w ih =>
      by_cases h : a ≤ Γ.ℓ e
      · exact ⟨[],e,w,rfl,by simpa,by simpa⟩
      simp only [List.map_cons,List.sum_cons] at hi
      obtain ⟨l,f,r,eq,left,right⟩ := ih (by rintro rfl; simp at hi; contradiction)
        (a-Γ.ℓ e) (by linarith) (by linarith)
      refine ⟨e::l,f,r,by simp [eq],?_,?_⟩ <;> simp only [List.map_cons,List.sum_cons] <;> linarith
  have nn : 0 ≤ (π.map Γ.ℓ).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact Γ.nonneg e
  obtain ⟨l,e,r,eq,left,right⟩ := cut π ne ((π.map Γ.ℓ).sum/2) (by linarith) (by linarith)
  refine ⟨l,e,r,eq,left,?_⟩
  rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at right ⊢
  linarith

open private OrderedPartitions.radiiWithFewCrossings_aux_arc
  from GroupOptimization.DeltaModularIP.OrderedPartitions

private lemma intersection (S : Cell n) (e : Fin m) (cost : Γ.ℓ e ≤ 1/16)
    {r s : ℚ} (back : CutRadius Γ c r) (front : CutRadius Γ c s) :
    let Q := S ∩ backward Γ (Γ.D.tail e) r ∩ forward Γ (Γ.D.head e) s
    ∀ v ∈ Q, d Γ (Γ.D.tail e) v ≤ ↑(1/4 : ℚ) ∧ d Γ v (Γ.D.tail e) ≤ ↑(1/4 : ℚ) := by
  intro Q v hv
  obtain ⟨a,b⟩ := mem_inter.mp hv
  have hr := (OrderedPartitions.radiiWithFewCrossings_aux_le (Γ := Γ)
    (r := r) (by linarith [back.2.2]) v (Γ.D.tail e)).mp (mem_filter.mp (mem_inter.mp a).2).2
  have hs := (OrderedPartitions.radiiWithFewCrossings_aux_le (Γ := Γ)
    (r := s) (by linarith [front.2.2]) (Γ.D.head e) v).mp (mem_filter.mp b).2
  let M := Shared.Flow.Orders.metric Γ.D Γ.ℓ Γ.nonneg
  constructor <;> apply (OrderedPartitions.radiiWithFewCrossings_aux_le (by norm_num) _ _).mpr
  · refine (M.tri _ (Γ.D.head e) _).trans ?_
    exact (add_le_add ((OrderedPartitions.radiiWithFewCrossings_aux_arc Γ e).trans cost)
      (hs.trans front.2.2)).trans (by norm_num)
  exact hr.trans (back.2.2.trans (by norm_num))

open private OrderedPartitions.leavesOfTheTree_aux_filter
  from GroupOptimization.DeltaModularIP.OrderedPartitions

private def regular (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (arcs : List (Fin m))
    (bs : List (Cell n)) :=
  ∀ B ∈ bs, BasicBall Γ c B ∧ crossings Γ arcs B ≤ 33 * (c : ℕ)

private lemma controlled {bs : List (Cell n)} (reg : regular Γ c arcs bs)
    (len : bs.length ≤ 2 * cH c) {X : Cell n} (hx : Combination bs X) :
    CNSet Γ c X ∧ good Γ c arcs X := by
  refine ⟨⟨bs,len.trans (Nat.le_add_right ..),fun B hb ↦ (reg B hb).1,hx⟩,?_⟩
  have bound : (arcs.filter fun e ↦ decide (∃ B ∈ bs, Crosses Γ B e)).length ≤
      bs.length * (33 * (c : ℕ)) := by
    clear hx len
    induction bs with
    | nil => simp
    | cons B bs ih =>
      rw [List.length_cons,add_mul,one_mul,add_comm]
      refine (OrderedPartitions.leavesOfTheTree_aux_filter arcs (fun e ↦ decide (Crosses Γ B e))
        (fun e ↦ decide (∃ V ∈ bs, Crosses Γ V e)) _ ?_).trans (Nat.add_le_add
        (reg B List.mem_cons_self).2 (ih fun V hv ↦ reg V (List.mem_cons_of_mem B hv)))
      simp
  have sub : crossings Γ arcs X ≤ (arcs.filter fun e ↦ decide (∃ B ∈ bs, Crosses Γ B e)).length +
      (arcs.filter fun _ ↦ false).length := by
    apply OrderedPartitions.leavesOfTheTree_aux_filter
    simp only [decide_eq_true_eq,Bool.false_eq_true,or_false]
    intro e he
    by_contra! h
    have diff := (OrderedPartitions.emptyingALeaf_aux_comb ..).mp hx (Γ.D.tail e) (Γ.D.head e)
      (fun B hb ↦ by specialize h B hb; unfold Crosses Enters at h; tauto)
    unfold Crosses Enters at he
    tauto
  have he : (arcs.filter fun _ ↦ false) = [] := by simp
  rw [he,List.length_nil,add_zero] at sub
  apply sub.trans
  refine (bound.trans (Nat.mul_le_mul_right _ len)).trans ?_
  unfold cD
  nlinarith

private lemma four (all : complete Γ c states)
    {bs : List (Cell n)} {S L B F : Cell n} {l r : List (Fin m)}
    (reg : regular Γ c arcs bs) (reg' : regular Γ c arcs (bs ++ [B,F]))
    (len : (bs ++ [B,F]).length ≤ 2 * cH c) (cs : Combination bs S)
    (cl : Combination bs L) (dis : Disjoint L S)
    (cent : ∃ v, ∀ x ∈ S ∩ B ∩ F, d Γ v x ≤ ↑(1/4 : ℚ) ∧ d Γ x v ≤ ↑(1/4 : ℚ))
    (child : ∀ A D p, NextChild S B F A l r p → Disjoint D A →
      Combination (bs ++ [B,F]) A → Combination (bs ++ [B,F]) D →
      path Γ c arcs states (A ∪ D) D) :
    path Γ c arcs states (S ∪ L) L := by
  let X := (S ∩ B) \ F
  let Y := (S ∩ F) \ B
  let Z := S \ (B ∪ F)
  let N := X ∪ (Y ∪ (Z ∪ L))
  have same (x y) (h : ∀ U ∈ bs ++ [B,F], x ∈ U ↔ y ∈ U) :
      (x ∈ X ↔ y ∈ X) ∧ (x ∈ Y ↔ y ∈ Y) ∧ (x ∈ Z ↔ y ∈ Z) ∧ (x ∈ L ↔ y ∈ L) := by
    have ha := (OrderedPartitions.emptyingALeaf_aux_comb ..).mp cs x y (fun U hu ↦ h U (by simp [hu]))
    have hb := h B (by simp)
    have hf := h F (by simp)
    simp only [X,Y,Z,mem_sdiff,mem_inter,mem_union,ha,hb,hf,iff_self,true_and]
    exact (OrderedPartitions.emptyingALeaf_aux_comb ..).mp cl x y (fun U hu ↦ h U (by simp [hu]))
  have cx := (OrderedPartitions.emptyingALeaf_aux_comb _ X).mpr fun x y h ↦ (same x y h).1
  have cy := (OrderedPartitions.emptyingALeaf_aux_comb _ Y).mpr fun x y h ↦ (same x y h).2.1
  have cz := (OrderedPartitions.emptyingALeaf_aux_comb _ Z).mpr fun x y h ↦ (same x y h).2.2.1
  have cl' := (OrderedPartitions.emptyingALeaf_aux_comb (bs ++ [B,F]) L).mpr
    fun x y h ↦ (same x y h).2.2.2
  have unionC {a b : Cell n} {u} (ca : Combination u a) (cb : Combination u b) :
      Combination u (a ∪ b) := by
    refine (OrderedPartitions.emptyingALeaf_aux_comb ..).mpr fun x y h ↦ ?_
    simp only [mem_union,(OrderedPartitions.emptyingALeaf_aux_comb ..).mp ca x y h,
      (OrderedPartitions.emptyingALeaf_aux_comb ..).mp cb x y h]
  have sub : N ⊆ S ∪ L := by
    intro a ha
    simp only [N,X,Y,Z,mem_union,mem_inter,mem_sdiff] at ha ⊢
    tauto
  have eq : (S ∪ L) \ N = S ∩ B ∩ F := by
    ext x
    have h : x ∈ L → x ∉ S := fun h ↦ disjoint_left.mp dis h
    simp only [N,X,Y,Z,mem_union,mem_inter,mem_sdiff]
    tauto
  have start : path Γ c arcs states (S ∪ L) N := by
    by_cases ss : S ∪ L ⊆ N
    · rw [Subset.antisymm ss sub]; exact .refl
    obtain ⟨mem,g⟩ := controlled reg (by simp at len; omega) (unionC cs cl)
    refine Relation.ReflTransGen.single ⟨all.1 _ mem,all.1 _ (controlled reg' len
      (unionC cx (unionC cy (unionC cz cl')))).1,⟨sub,ss⟩,g,cent.choose,
      sdiff_nonempty.mpr ss,?_⟩
    rw [eq]; exact cent.choose_spec
  have next (A D : Cell n) (p : List (Fin m)) (a : A.Nonempty → NextChild S B F A l r p) (d : Disjoint D A)
      (ca : Combination (bs ++ [B,F]) A) (cd : Combination (bs ++ [B,F]) D) :
      path Γ c arcs states (A ∪ D) D := by
    rcases A.eq_empty_or_nonempty with h|h
    · rw [h,empty_union]; exact .refl
    exact child _ _ _ (a h) d ca cd
  refine Relation.ReflTransGen.trans start (Relation.ReflTransGen.trans
    (next X _ l (fun h ↦ ⟨h,.inl ⟨rfl,rfl⟩⟩) ?_ cx (unionC cy (unionC cz cl')))
    (Relation.ReflTransGen.trans (next Y _ r (fun h ↦ ⟨h,.inr (.inl ⟨rfl,rfl⟩)⟩) ?_ cy
      (unionC cz cl')) (next Z _ [] (fun h ↦ ⟨h,.inr (.inr ⟨rfl,rfl⟩)⟩) ?_ cz cl')))
  all_goals
    apply disjoint_left.mpr
    intro x hx hx'
    have h : x ∈ L → x ∉ S := fun h ↦ disjoint_left.mp dis h
    simp only [X,Y,Z,mem_union,mem_inter,mem_sdiff] at hx hx'
    tauto

private lemma tree (all : complete Γ c states) (ws : List (Walk Γ.D)) (short : ShortList Γ c ws)
    (os : List (Opened Γ)) (op : List.Forall₂ Opened.Opens ws os)
    (ζ : List (List (Fin m))) (seg : Segments os ζ)
    (S L : Cell n) (bs : List (Cell n)) (z : List (List (Fin m))) (t : ℕ)
    (room : t ≤ cR c) (dis : Disjoint L S) (cs : Combination bs S) (cl : Combination bs L)
    (reg : regular Γ c (ws.flatMap Walk.arcs) bs)
    (size : bs.length + 2 * (z.length * cR c - t) ≤ 2 * cH c)
    (small : ∀ p ∈ z, (p.map Γ.ℓ).sum ≤ 1/16)
    (cont : ∀ T extra, Branch Γ c ws T S z t extra →
      Branch Γ c ws T univ ζ 0 (bs ++ extra)) :
    path Γ c (ws.flatMap Walk.arcs) states (S ∪ L) L := by
  by_cases ne : S = ∅
  · rw [ne,empty_union]; exact .refl
  match z with
  | [] =>
    have finish := cont S [] (.leaf t)
    rw [List.append_nil] at finish
    exact leafPath all ⟨ws,short,os,op,ζ,seg,S,nonempty_iff_ne_empty.mpr ne,bs,finish⟩ L dis cl
  | π :: z =>
    simp only [List.length_cons,Nat.add_mul,one_mul] at size
    by_cases skip : π = [] ∨ t = cR c
    · exact tree all ws short os op ζ seg S L bs z 0 (Nat.zero_le _) dis cs cl reg
        (by omega) (fun p hp ↦ small p (List.mem_cons_of_mem _ hp))
        fun T u h ↦ cont T u (.skip skip h)
    obtain ⟨l,e,r,med⟩ := median Γ π (fun h ↦ skip (.inl h))
    have room' := lt_of_le_of_ne room (fun h ↦ skip (.inr h))
    have hπ := small π List.mem_cons_self
    have he : Γ.ℓ e ≤ 1/16 := by
      have h : [e].Sublist π := by rw [med.1]; exact (List.singleton_sublist.mpr
        (by simp))
      simpa using (OrderedPartitions.halvingAPart_aux_sum Γ h).trans hπ
    obtain ⟨u,_,hu,_,bu,_⟩ := radiiWithFewCrossings ws short (Γ.D.tail e)
    obtain ⟨_,v,_,hv,_,bv⟩ := radiiWithFewCrossings ws short (Γ.D.head e)
    let B := backward Γ (Γ.D.tail e) u
    let F := forward Γ (Γ.D.head e) v
    have reg' : regular Γ c (ws.flatMap Walk.arcs) (bs ++ [B,F]) := by
      intro U hU
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hU
      rcases hU with h|rfl|rfl
      · exact reg _ h
      · exact ⟨⟨_,_,hu.1,.inl rfl⟩,bu⟩
      · exact ⟨⟨_,_,hv.1,.inr rfl⟩,bv⟩
    refine four (l := l) (r := r) all reg reg' (by simp; omega) cs cl dis
      ⟨_,intersection S e he hu hv⟩ ?_
    intro A D p child dis' ca cd
    refine tree all ws short os op ζ seg A D (bs ++ [B,F]) (p::z) (t+1) room' dis'
      ca cd reg' (by simp only [List.length_append,List.length_cons,List.length_nil,
        Nat.add_mul,one_mul]; omega) ?_ ?_
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · rcases child.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
        · linarith [med.2.1]
        · linarith [med.2.2]
        norm_num
      exact small q (List.mem_cons_of_mem _ h)
    intro T extra h
    rw [List.append_assoc]
    exact cont T (B::F::extra) (.cut room' med hu hv rfl rfl bu bv child h)
termination_by (z.length, cR c - t)
decreasing_by all_goals simp_wf; omega

private lemma openedSize (ws : List (Walk Γ.D)) (os : List (Opened Γ))
    (op : List.Forall₂ Opened.Opens ws os) :
    (os.flatMap (fun W ↦ W.path.arcs)).Subperm (ws.flatMap Walk.arcs) ∧ os.length = ws.length := by
  induction op with
  | nil => exact ⟨.refl _,rfl⟩
  | @cons W O _ _ h _ ih =>
    refine ⟨List.Subperm.append ?_ ih.1,by simp [ih.2]⟩
    unfold Opened.Opens at h
    split at h
    · subst W; exact .refl _
    exact (List.sublist_append_left ..).subperm.trans h.2.perm.symm.subperm

private lemma traverse (all : complete Γ c states) (ws : List (Walk Γ.D)) (short : ShortList Γ c ws) :
    path Γ c (ws.flatMap Walk.arcs) states univ ∅ := by
  obtain ⟨os,op⟩ := openAll ws short
  obtain ⟨M,div⟩ := splitting Γ (fun W : Opened Γ ↦ W.path.arcs) (1/16) os
  have z := OrderedPartitions.leavesOfTheTree_aux_many
    (fun W : Opened Γ ↦ W.path.arcs) (by norm_num) div
  obtain ⟨⟨_,h,s⟩,eq⟩ := openedSize ws os op
  have len : ((os.flatMap fun W ↦ W.path.arcs).map Γ.ℓ).sum ≤ (c : ℕ) :=
    (h.map Γ.ℓ).sum_eq.ge.trans ((OrderedPartitions.halvingAPart_aux_sum Γ s).trans short.2.1)
  have hw : (os.length : ℚ) ≤ (c : ℕ) := by exact_mod_cast eq.le.trans short.1
  have hh := z.1
  have hp : 0 ≤ (((os.flatMap fun W ↦ W.path.arcs).filter
      fun e ↦ decide (1/16 < Γ.ℓ e)).length : ℚ) := by positivity
  have hlen : (M.flatten.length : ℚ) ≤ 49 * (c : ℕ) := by linarith
  have count : M.flatten.length ≤ 49 * (c : ℕ) := by exact_mod_cast hlen
  rw [← union_empty (univ : Cell n)]
  refine tree all ws short os op M.flatten ⟨M,div,.refl _⟩ univ ∅ [] M.flatten 0
    (Nat.zero_le _) (by simp) ⟨fun _ ↦ true,by simp⟩ ⟨fun _ ↦ false,by simp⟩
    (by simp [regular]) ?_ ?_ (fun _ _ h ↦ h)
  · simp only [List.length_nil,Nat.sub_zero,zero_add]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ count)
  intro p h
  obtain ⟨_,_,_,_,l⟩ := z.2.2 _ h
  exact l

private lemma width (c : ℕ+) : cD c + 5 * cK c ≤ 20000 * (c : ℕ) ^ 2 * cR c := by
  have a : 1 ≤ cR c := by unfold cR; omega
  have b : (c : ℕ) ≤ (c : ℕ)^2 := by nlinarith [c.2]
  have h := b.trans (Nat.le_mul_of_pos_right _ a)
  unfold cK cD cH
  nlinarith

open Shared.Flow.Orders (near metric distance distance_le route gain)
open private OrderedPartitions.directedAcyclicGraph_aux_main
  OrderedPartitions.directedAcyclicGraph_aux_chains OrderedPartitions.directedAcyclicGraph_aux_valid
  OrderedPartitions.directedAcyclicGraph_aux_main_mem OrderedPartitions.directedAcyclicGraph_aux_chains_mem
  from GroupOptimization.DeltaModularIP.OrderedPartitions

variable {G : Type} [AddCommGroup G]

private def plain (A : OrderedPartitions.Network G n m) : OrderedPartitions.Network Unit n m :=
  ⟨⟨A.D.toArcEndpoints, fun _ ↦ ()⟩,A.loopless,A.ℓ,A.nonneg⟩

private def forget (A : OrderedPartitions.Network G n m) (W : Walk A.D) : Walk (plain A).D :=
  ⟨W.start,W.finish,W.arcs,by
    have h := W.follows
    generalize W.arcs = es, W.start = x at h ⊢
    induction es generalizing x with
    | nil => exact h
    | cons a es ih => exact ⟨h.1,ih _ h.2⟩⟩

private def catalog (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) :=
  (univ : Cell n) :: ∅ :: (OrderedPartitions.directedAcyclicGraph_aux_main Γ c ++
    (OrderedPartitions.directedAcyclicGraph_aux_chains Γ c).flatMap Chain.stages)

private lemma listed (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) :
    complete Γ c (catalog Γ c) := by
  constructor
  · intro S h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      ((OrderedPartitions.directedAcyclicGraph_aux_main_mem S).mpr h)))
  intro C h
  refine ⟨OrderedPartitions.directedAcyclicGraph_aux_valid C h,?_⟩
  intro S hs
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨C,(OrderedPartitions.directedAcyclicGraph_aux_chains_mem C).mpr h,hs⟩)))

private abbrev Node (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) :=
  Fin (catalog Γ c).length

private def index (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (X : Cell n) : Node Γ c :=
  if X = univ then ⟨0,by simp [catalog]⟩ else
  if X = ∅ then ⟨1,by simp [catalog]⟩ else
  if h : X ∈ catalog Γ c then (List.mem_iff_get.mp h).choose else ⟨0,by simp [catalog]⟩

private lemma lookup {X : Cell n} (hx : X ∈ catalog Γ c) :
    (catalog Γ c).get (index Γ c X) = X := by
  unfold index
  split
  · subst X; rfl
  split
  · subst X; rfl
  exact (List.mem_iff_get.mp hx).choose_spec

private abbrev Link (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) :=
  (Node Γ c × Node Γ c) × Fin n

private def allowed (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) (a : Link Γ c) :=
  let X := (catalog Γ c).get a.1.1
  let Y := (catalog Γ c).get a.1.2
  decide (Y ⊂ X ∧ X \ Y ⊆ near (metric Γ.D Γ.ℓ Γ.nonneg) a.2)

private def links (Γ : OrderedPartitions.Network Unit n m) (c : ℕ+) :=
  let R := List.finRange (catalog Γ c).length
  ((R.product R).product (List.finRange n)).filter (allowed Γ c)

private lemma link_mem (a : Link Γ c) :
    a ∈ links Γ c ↔ allowed Γ c a := by
  rcases a with ⟨⟨i,j⟩,v⟩
  simp [links]

private def graph (A : OrderedPartitions.Network G n m) (c : ℕ+) : Stages n G where
  size := (catalog (plain A) c).length
  count := (links (plain A) c).length
  X := (catalog (plain A) c).get
  start := index (plain A) c univ
  finish := index (plain A) c ∅
  src i := ((links (plain A) c).get i).1.1
  dst i := ((links (plain A) c).get i).1.2
  center i := ((links (plain A) c).get i).2
  φ i := gain A.D A.ℓ ((links (plain A) c).get i).2

private lemma attain (A : OrderedPartitions.Network G n m) (u v : Fin n)
    (h : distance A.D A.ℓ u v ≤ 1/4) :
    Near A.D A.ℓ u v ∧ d A u v ≤ ↑(1/4 : ℚ) ∧
    ∃ W : Walk A.D, W.start = u ∧ W.finish = v ∧ ↑(W.arcs.map A.ℓ).sum = d A u v ∧
      W.gain = gain A.D A.ℓ u v := by
  obtain ⟨W,hu,hv,len,hg⟩ := route A.D A.ℓ A.nonneg u v (by linarith)
  have least : IsLeast {r : ℚ | ∃ W : Walk A.D, W.start = u ∧ W.finish = v ∧
      (W.arcs.map A.ℓ).sum = r} (W.arcs.map A.ℓ).sum := by
    refine ⟨⟨W,hu,hv,rfl⟩,?_⟩
    rintro r ⟨P,rfl,rfl,rfl⟩
    exact len.trans (distance_le _ _ A.nonneg _ _ P.follows)
  have eq : d A u v = ↑(W.arcs.map A.ℓ).sum := by
    unfold d
    dsimp only
    split
    · rename_i h
      rw [h.choose_spec.unique least]
    exact False.elim (by rename_i bad; exact bad ⟨_,least⟩)
  exact ⟨⟨_,hu,hv,len.trans h⟩,eq.le.trans (WithTop.coe_le_coe.mpr (len.trans h)),
    W,hu,hv,eq.symm,hg⟩

set_option maxHeartbeats 1200000 in
private lemma valid [Fintype G] (A : OrderedPartitions.Network G n m) (c : ℕ+) :
    (graph A c).Valid A.D A.ℓ := by
  refine ⟨lookup (Γ := plain A) (c := c) (X := univ) List.mem_cons_self,
    lookup (Γ := plain A) (c := c) (X := ∅) (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
  intro i
  have h := (link_mem _).mp ((links (plain A) c).get_mem i)
  unfold allowed at h
  obtain ⟨sub,close⟩ := of_decide_eq_true h
  refine ⟨sub,?_⟩
  intro Q
  let u := (graph A c).center i
  have reach (x) (hx : x ∈ Q) : distance A.D A.ℓ u x ≤ 1/4 ∧ distance A.D A.ℓ x u ≤ 1/4 :=
    (mem_filter.mp (close hx)).2
  have f (x) (hx : x ∈ Q) := attain A u x (reach x hx).1
  have b (x) (hx : x ∈ Q) := attain A x u (reach x hx).2
  refine ⟨fun x h ↦ ⟨(f x h).1,(b x h).1⟩,fun cycles e t h len ↦ ?_⟩
  exact (potentialsOnAPiece A cycles Q u ⟨sdiff_nonempty.mpr sub.2,
    fun x hx ↦ ⟨(f x hx).2.1,(b x hx).2.1⟩⟩ (gain A.D A.ℓ u)
      (fun x hx ↦ (f x hx).2.2) e t h len).symm

private lemma liftPath (A : OrderedPartitions.Network G n m) (c : ℕ+) (es : List (Fin m))
    (P : Node (plain A) c → Prop)
    (test : ∀ X ∈ catalog (plain A) c, good (plain A) c es X → P (index (plain A) c X))
    {X Y : Cell n} (h : path (plain A) c es (catalog (plain A) c) X Y)
    (endok : good (plain A) c es Y) :
    Relation.ReflTransGen (fun i j ↦ P i ∧ P j ∧
      ∃ a, (graph A c).src a = i ∧ (graph A c).dst a = j)
        (index (plain A) c X) (index (plain A) c Y) := by
  induction h with
  | refl => exact .refl
  | @tail S T _ edge ih =>
    obtain ⟨listedS,listedT,sub,g,v,center⟩ := edge
    let e : Link (plain A) c := ((index (plain A) c S,index (plain A) c T),v)
    have mem : e ∈ links (plain A) c := by
      apply (link_mem e).mpr
      unfold allowed
      dsimp only [e]
      rw [lookup listedS,lookup listedT]
      apply decide_eq_true
      refine ⟨sub,fun x hx ↦ mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have eq := OrderedPartitions.radiiWithFewCrossings_aux_le
        (Γ := plain A) (by norm_num : (1:ℚ)/4 < 1)
      exact ⟨(eq _ _).mp (center.2 x hx).1,(eq _ _).mp (center.2 x hx).2⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    exact (ih g).tail ⟨test S listedS g,test T listedT endok,j,
      congrArg (fun a ↦ a.1.1) hj,congrArg (fun a ↦ a.1.2) hj⟩

private lemma orders (A : OrderedPartitions.Network G n m) (c : ℕ+) :
    (graph A c).Orders A.D A.ℓ c := by
  intro L count es len P
  let f : ArcPath A.D ⊕ SimpleCycle A.D → Walk (plain A).D :=
    Sum.elim (fun p ↦ forget A p.toWalk) (fun p ↦ forget A p.toWalk)
  have eq : (L.map f).flatMap Walk.arcs = es := by
    unfold es
    rw [List.flatMap_map]
    congr 1
    funext p
    cases p <;> rfl
  have short : ShortList (plain A) c (L.map f) := by
    refine ⟨by simpa using count,by rw [eq]; exact len,?_⟩
    intro W hW
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hW
    cases p with
    | inl p => exact .inl p.simple
    | inr p => exact .inr ⟨p.closed,p.nonempty,p.nodupVerts⟩
  have h := traverse (listed (plain A) c) _ short
  rw [eq] at h
  refine liftPath A c es P ?_ h ?_
  · intro X hx bound
    unfold P
    change es.countP (fun e ↦ decide (¬(A.D.tail e ∈ (catalog (plain A) c).get (index (plain A) c X) ↔
      A.D.head e ∈ (catalog (plain A) c).get (index (plain A) c X)))) ≤ _
    rw [lookup hx,List.countP_eq_length_filter]
    have same : (fun e ↦ decide (¬(A.D.tail e ∈ X ↔ A.D.head e ∈ X))) =
        fun e ↦ decide (Crosses (plain A) X e) := by
      funext e
      by_cases t : A.D.tail e ∈ X <;> by_cases b : A.D.head e ∈ X <;>
        simp [Crosses,Enters,plain,t,b]
    rw [same]
    exact le_trans bound (width c)
  simp [good,crossings,Crosses,Enters]

open private OrderedPartitions.directedAcyclicGraph_aux_mainSP
  OrderedPartitions.directedAcyclicGraph_aux_chainsSP OrderedPartitions.directedAcyclicGraph_aux_table
  OrderedPartitions.directedAcyclicGraph_aux_filter OrderedPartitions.directedAcyclicGraph_aux_diff
  from GroupOptimization.DeltaModularIP.OrderedPartitions

open GroupSFM GroupConstrainedIP
open Shared.Flow.Orders (Menu)

section

variable {Ω : Type} {E : Env Ω} {N M : Ω → ℕ}
  {H : ∀ i, OrderedPartitions.Network Unit (N i) (M i)}

private lemma catalogSP (c : ℕ+) (hn : SP E (fun i ↦ .idx (N i)))
    (arcs : SP E (fun i ↦ .vec (M i) fun e ↦ .endpoints ((H i).D.tail e,(H i).D.head e)))
    (hw : SP E (fun i ↦ .rats (H i).ℓ)) :
    SP E (fun i ↦ .list .mask (catalog (H i) c)) := by
  have main := OrderedPartitions.directedAcyclicGraph_aux_mainSP (H := H) c hn arcs hw
  have data := OrderedPartitions.directedAcyclicGraph_aux_table (H := H) hn arcs hw
  have chains := OrderedPartitions.directedAcyclicGraph_aux_chainsSP c main data
  have mid : SP E (fun i ↦ .list .mask
      ((OrderedPartitions.directedAcyclicGraph_aux_chains (H i) c).flatMap Chain.stages)) :=
    chains.flatList (f := fun _ ↦ Chain.stages) (enc := fun _ ↦ Value.mask)
      (fun _ _ a ↦ a.snd.snd.fst)
  exact (hn.univ.singleton (e := fun _ ↦ Value.mask)).append
    ((hn.empty.singleton (e := fun _ ↦ Value.mask)).append (main.append mid))

private def pairIndex (a : Link Γ c) : Value :=
  .pair (.endpoints a.1) (.idx a.2.val)

private lemma linksSP (c : ℕ+) (hn : SP E (fun i ↦ .idx (N i)))
    (sets : SP E (fun i ↦ .list .mask (catalog (H i) c)))
    (close : SP E (fun i ↦ .vec (N i) fun v ↦
      .mask (near (metric (H i).D (H i).ℓ (H i).nonneg) v))) :
    SP E (fun i ↦ .list (pairIndex (Γ := H i) (c := c)) (links (H i) c)) := by
  unfold links
  refine OrderedPartitions.directedAcyclicGraph_aux_filter
    ((sets.len.finRange.product sets.len.finRange).product hn.finRange) ?_
  intro D l a
  have t := (close.pull l).get a.snd
  have X := (sets.pull l).listGet a.fst.fst
  have Y := (sets.pull l).listGet a.fst.snd
  exact ((Y.subset X).conj (X.subset Y).neg).conj
    ((OrderedPartitions.directedAcyclicGraph_aux_diff X Y).subset t)

end

private structure Input where
  n : ℕ
  m : ℕ
  l : ℕ
  G : Type
  add : AddCommGroup G
  number : Fin l ≃ G
  A : OrderedPartitions.Network G n m
  w : IP.Fractions m
  eq : w.val = A.ℓ

attribute [local instance] Input.add

private def Input.labels (i : Input) : Labelling.{0} i.m :=
  ⟨i.l,i.G,i.add,i.number,i.A.D.gain,i.number ⟨0, Nat.zero_lt_of_lt (i.number.symm 0).isLt⟩⟩

private def Input.size (i : Input) := i.n + i.m + i.l

private def Input.src (i : Input) := directedInput i.number i.A.D i.w

private def Input.out (c : ℕ+) (i : Input) := (graph i.A c).output i.number

section

variable {Ω : Type} {E : Env Ω} (I : Ω → Input)

private lemma inputWords : Time (fun t ↦ (I t).size) (fun t ↦ (I t).src.words) := by
  have hn : Time (fun t ↦ (I t).size) (fun t ↦ (I t).n) :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have hm : Time (fun t ↦ (I t).size) (fun t ↦ (I t).m) :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have hk : Time (fun t ↦ (I t).size) (fun t ↦ (I t).l) :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  refine WordCost.pair (hn.add (.const 1)) (WordCost.pair ?_
    (WordCost.pair (WordCost.fractions hm) ?_))
  · exact WordCost.vec hk (WordCost.vec (hk.pull Sigma.fst)
      (WordCost.index ((hk.pull Sigma.fst).pull Sigma.fst)))
  exact WordCost.vec hm (WordCost.pair (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
    (WordCost.index (hn.pull Sigma.fst))) (WordCost.index (hk.pull Sigma.fst)))

private lemma encodeSP (a : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ (Shared.Flow.Orders.make (I i).A.D (I i).A.ℓ (I i).A.nonneg 0).input
      (I i).number) := by
  have w : SP E (fun i ↦ .rats (I i).A.ℓ) :=
    a.snd.snd.fst.fractionValues.congr fun i ↦ by rw [(I i).eq]
  have e := a.snd.snd.snd
  have label : SP E (fun i ↦ (I i).labels.input) := by
    refine a.snd.fst.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
    · exact e.len.vec fun _ l j ↦ ((e.pull l).get (i := fun i ↦ i.2) j).snd
    refine (Run.zero E).congr fun i ↦ ?_
    let j : Fin (I i).l := ⟨0,Nat.zero_lt_of_lt ((I i).number.symm 0).isLt⟩
    exact congrArg (fun x : Fin (I i).l ↦ Value.idx x.val) ((I i).number.symm_apply_apply j).symm
  refine Shared.Flow.Orders.encode (L := fun i ↦ (I i).labels)
    (tail := fun i ↦ (I i).A.D.tail) (head := fun i ↦ (I i).A.D.head)
    0 (fun i ↦ (I i).A.nonneg) a.fst ?_ ?_ label w
  · exact e.len.vec fun _ l j ↦ ((e.pull l).get (i := fun i ↦ i.2) j).fst.fst
  exact e.len.vec fun _ l j ↦ ((e.pull l).get (i := fun i ↦ i.2) j).fst.snd

private lemma endpointsSP (c : ℕ+) (hn : SP E (fun i ↦ .idx (I i).n)) :
    SP E (fun i ↦ .endpoints ((graph (I i).A c).start,(graph (I i).A c).finish)) := by
  refine Run.both ((Run.zero E).congr ?_) (((hn.univ.subset hn.empty).ite
    (Run.zero E) (Run.one E)).congr ?_)
  · intro i
    simp [graph,index]
  intro i
  simp only [graph,index]
  by_cases h : (univ : Cell (I i).n) ⊆ ∅
  · have he := Subset.antisymm h (empty_subset _)
    simp [he]
  have he : (∅ : Cell (I i).n) ≠ univ := fun e ↦ h e.ge
  simp [he,h]

set_option maxHeartbeats 1000000 in
private lemma outputSP (c : ℕ+) (a : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ Input.out c (I i)) := by
  have w : SP E (fun i ↦ .rats (I i).A.ℓ) :=
    a.snd.snd.fst.fractionValues.congr fun i ↦ by rw [(I i).eq]
  have e := a.snd.snd.snd
  have sets := catalogSP (H := fun i ↦ plain (I i).A) c a.fst
    (e.len.vec fun _ l j ↦ ((e.pull l).get (i := fun i ↦ i.2) j).fst) w
  have plan := encodeSP I a
  have edges := linksSP (H := fun i ↦ plain (I i).A) c a.fst sets plan.snd.fst
  refine (endpointsSP I c a.fst).both (sets.both (edges.len.vec ?_))
  intro D l j
  have arc := (edges.pull l).listGet (i := fun i ↦ i.2) j
  exact arc.fst.both (arc.snd.both ((plan.snd.snd.pull l).get arc.snd))

end

private lemma compute (c : ℕ+) :
    ∃ (program : Program) (d e : ℕ), ∀ i : Input,
      StrongRun program d e i.size i.src (fun out ↦ out = Input.out c i) := by
  let data (i : Input) := (i.size,i.src,Input.out c i)
  let Ω := Set.range data
  let I : Ω → Input := fun x ↦ x.property.choose
  let E := Certificates.make (fun x ↦ (I x).size) (fun x ↦ (I x).src) (inputWords I)
  have code := outputSP I c (E := E) (Run.arg E)
  obtain ⟨q,t,run,ht,e,hb⟩ := Seed.Integral.simulated (code.integer fun _ ↦ rfl)
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨.code q,d,e,fun i ↦ ?_⟩
  let x : Ω := ⟨data i,i,rfl⟩
  have eq : data (I x) = data i := x.property.choose_spec
  unfold data at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨size,src,out⟩ := eq
  rw [← size,← src,← out]
  exact ⟨t x,_,.code (run x),(Seed.Integral.noCalls (run x)).1,hd x,
    hb x (start (I x).src).width (le_max_right _ _),rfl⟩

private lemma solve (c : ℕ+) :
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : IP.Fractions m),
      Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) →
      StrongRun program d e (n + m + l) (directedInput number Γ w) fun out ↦
        ∃ D : Stages n G, out = D.output number ∧ D.Valid Γ w.val ∧ D.Orders Γ w.val c := by
  obtain ⟨q,d,e,run⟩ := compute c
  refine ⟨q,d,e,?_⟩
  intro G inst n m l number Γ w loopless nn
  let A : OrderedPartitions.Network G n m := ⟨Γ,loopless,w.val,nn⟩
  let _ := Fintype.ofEquiv _ number
  obtain ⟨t,out,exec,calls,time,bits,eq⟩ := run ⟨n,m,l,G,inst,number,A,w,rfl⟩
  exact ⟨t,out,exec,calls,time,bits,graph A c,eq,valid A c,orders A c⟩

end orderedPartitions_aux_schedule

/-- Lemma 13.10 (Ordered partitions). Construct a polynomial-size stage DAG in
strongly polynomial time. Every short list admits an order with few crossings.
Supply the piece potentials under the nonzero cycle length hypothesis. The
trivial group includes the case of unlabelled arcs. -/
theorem orderedPartitions (cC : ℕ) (hc : 1 ≤ cC) :
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : IP.Fractions m),
      Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) →
      StrongRun program d e (n + m + l) (directedInput number Γ w) fun out ↦
        ∃ D : Stages n G, out = D.output number ∧ D.Valid Γ w.val ∧ D.Orders Γ w.val cC := by
  exact orderedPartitions_aux_schedule.solve ⟨cC,hc⟩

end GroupOptimization.DeltaModularIP
end

import GroupOptimization.DeltaModularIP.SignedSumTrees.StarRefinement.Materialize

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section StarLookup

open Turing.MultiTapeTM GroupSFM.Machine.Tape
open LaminarTrees.Data (bag)
open private ratEncoding ratEncoding_eq from GroupOptimization.TU.TreePathRecognition

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : Ω → SignedTree}
  {b : Ω → StarRefinement.Bag}

private def starRefinement_aux_info {e : ℕ} (d : starRefinement_aux_data e) :=
  let payload := match d.kind with
    | .graphic _ G => Value.pair (.idx 1) (graphInput G.tail G.head)
    | .cographic _ H => Value.pair (.idx 2) (graphInput H.tail H.head)
    | .sporadic cls => Value.pair (.idx 3) (.vec e fun i ↦ .idx (cls i).val)
  Value.pair (.integerMatrix d.A) payload

private theorem starRefinement_aux_listEq {xs ys : Ω → List ℕ}
    (hx : Seed.SP E (fun i ↦ .list .idx (xs i))) (hy : Seed.SP E (fun i ↦ .list .idx (ys i))) :
    Seed.SP E (fun i ↦ .bit (decide (xs i = ys i))) := by
  have test := hx.len.all (R := fun i j ↦ (xs i).get j = (ys i)[j.val]?.getD 0)
    (fun D l hj ↦ ((hx.pull l).listGet (i := fun j ↦ j.2) hj).eq
      ((hy.pull l).graphRealization_aux_listAt hj (Seed.Run.zero D)))
  refine ((hx.len.eq hy.len).conj test).iff fun i ↦ ?_
  constructor
  · rintro ⟨len,h⟩
    apply List.ext_getElem len
    intro k hk hk'
    simpa [hk'] using h ⟨k,hk⟩
  · intro he
    rw [he]
    exact ⟨rfl,fun j ↦ by simp [j.isLt]⟩

private theorem starRefinement_aux_oldWords {a : Ω → Bag}
    (h : Seed.SP E (fun u ↦ (a u).encode)) (ht : ∀ u, TU (a u).A) :
    Seed.SP E (fun u ↦ .list .idx (bag (starRefinement_aux_bag (a u)))) := by
  have fields := signedFactorization_aux_parse (enc := ratEncoding)
    (l := fun u ↦ (starRefinement_aux_bag (a u)).encode) (starRefinement_aux_bagCode h ht)
  refine starRefinement_aux_unpack (fields.congr ?_) (h.words.add (.const 3)) fun i ↦
    starRefinement_aux_bagBound _
  intro i
  have tu : ∀ r (A : Matrix (Fin r) (Fin (starRefinement_aux_bag (a i)).edges) ℤ),
      (starRefinement_aux_bag (a i)).rep = .matrix r A → TU A := by
    intro r A he
    simp only [starRefinement_aux_bag] at he
    cases hk : (a i).kind <;> rw [hk] at he <;> cases he <;> exact ht i
  rw [LaminarTrees.Data.bag_eq _ tu,packets,Value.list_map]
  simp only [ratEncoding_eq]

private theorem starRefinement_aux_oldEq {a : Ω → Bag}
    (h : Seed.SP E (fun u ↦ (a u).encode)) (ht : ∀ u, TU (a u).A)
    (hb : Seed.SP E (fun u ↦ .list .idx (bag (b u))))
    (hu : ∀ u r (A : Matrix (Fin r) (Fin (b u).edges) ℤ), (b u).rep = .matrix r A → TU A) :
    Seed.SP E (fun u ↦ .bit (decide (starRefinement_aux_bag (a u) = b u))) := by
  refine (starRefinement_aux_listEq (starRefinement_aux_oldWords h ht) hb).iff fun i ↦
    starRefinement_aux_raw_inj ?_ (hu i)
  intro r A he
  simp only [starRefinement_aux_bag] at he
  cases hk : (a i).kind <;> rw [hk] at he <;> cases he <;> exact ht i

private theorem starRefinement_aux_isOld
    (h : Seed.SP E (fun u ↦ .list Bag.encode (S u).bags)) (hs : ∀ u, (S u).Valid (n u) false)
    (hb : Seed.SP E (fun u ↦ .list .idx (bag (b u))))
    (hu : ∀ u r (A : Matrix (Fin r) (Fin (b u).edges) ℤ), (b u).rep = .matrix r A → TU A) :
    Seed.SP E (fun u ↦ .bit (decide (starRefinement_aux_keep (S u) (b u)))) := by
  refine (starRefinement_aux_anyList (P := fun u a ↦ starRefinement_aux_bag a = b u)
    h ?_).iff fun i ↦ Iff.rfl
  intro D l ha
  exact starRefinement_aux_oldEq ha (fun i ↦ ((hs i.1).2.2 _ (List.get_mem ..)).1)
    (hb.pull l) (fun i ↦ hu i.1)

private theorem starRefinement_aux_readOld
    (h : Seed.SP E (fun u ↦ .list Bag.encode (S u).bags)) (hs : ∀ u, (S u).Valid (n u) false)
    (hb : Seed.SP E (fun u ↦ .list .idx (bag (b u))))
    (hu : ∀ u r (A : Matrix (Fin r) (Fin (b u).edges) ℤ), (b u).rep = .matrix r A → TU A)
    (ex : ∀ u, starRefinement_aux_keep (S u) (b u)) :
    Seed.SP E (fun u ↦ starRefinement_aux_info (starRefinement_aux_dataOf (S u) (b u))) := by
  let P := fun u (j : Fin (S u).bags.length) ↦ starRefinement_aux_bag ((S u).bags.get j) = b u
  have existsP (u) : ∃ j, P u j := by
    obtain ⟨a,ha,he⟩ := ex u
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨j,he⟩
  have select := h.len.selectIndex (R := P) existsP
    (fun D l hi ↦ starRefinement_aux_oldEq ((h.pull l).listGet (i := fun i ↦ i.2) hi)
      (fun i ↦ ((hs i.1).2.2 _ (List.get_mem ..)).1) (hb.pull l) (fun i ↦ hu i.1))
  have old := h.listGet (i := fun i ↦ GroupSFM.Machine.pick (existsP i)) select
  refine (old.fst.snd.both old.snd.snd).congr fun i ↦ ?_
  have eq := GroupSFM.Machine.pick_spec (existsP i)
  unfold P at eq
  rw [← eq,starRefinement_aux_data_init (hs i).1 (List.get_mem ..)]
  generalize (S i).bags.get (GroupSFM.Machine.pick (existsP i)) = a
  simp only [starRefinement_aux_info,starRefinement_aux_copy]
  cases a.kind <;> rfl

end StarLookup

section StarRecords

open StarRefinement (Display)
open LaminarTrees.Data (bag numbers index payload graphData table flags)
open LaminarTrees.Extra
open private ternary_of_tu from GroupOptimization.TU.SignedFactorization

variable {Ω : Type} {E : Env Ω} {v e : Ω → ℕ} {b : Ω → StarRefinement.Bag}
  {G : ∀ u, Polyhedra.Digraph (v u) (e u)} {tag : Ω → ℕ}

private theorem starRefinement_aux_decodeGraph
    (hw : Seed.SP E (fun i ↦ .idx (e i)))
    (h : Seed.SP E (fun i ↦ .list .idx (graphData (tag i) (G i)))) :
    Seed.SP E (fun i ↦ .pair (.idx (tag i)) (graphInput (G i).tail (G i).head)) := by
  have head := h.graphRealization_aux_listHead (Seed.Run.zero E)
  simp only [graphData,List.cons_append,List.nil_append] at h
  obtain ⟨hv,hs⟩ := starRefinement_aux_uncons (n := v)
    (xs := fun i ↦ numbers (index (G i).tail) ++ numbers (index (G i).head))
    h.graphRealization_aux_listTail
  obtain ⟨ht,hh⟩ := starRefinement_aux_slice hs (hw.congr fun _ ↦ by simp [numbers,index])
  refine head.both (hv.both (Seed.Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_))
  · exact (starRefinement_aux_unnums ht).congr fun i ↦ by
      apply Value.vec_eq (by simp [index])
      intro a c eq
      let f := fun j ↦ ((G i).tail j).val
      exact congrArg Value.idx ((List.get_ofFn f a).trans (congrArg f (Fin.ext eq)))
  · exact (starRefinement_aux_unnums hh).congr fun i ↦ by
      apply Value.vec_eq (by simp [index])
      intro a c eq
      let f := fun j ↦ ((G i).head j).val
      exact congrArg Value.idx ((List.get_ofFn f a).trans (congrArg f (Fin.ext eq)))

theorem starRefinement_aux_tuBlock {v e : ℕ} (G : Polyhedra.Digraph v e) :
    TU (LaminarTrees.tensionBlock G).matrix := by
  obtain ⟨N,⟨hE,hn⟩,_⟩ := BinaryMatroids.exists_column_matroid (overQ G.incidence) Set.univ
  exact (LaminarTrees.tension_spec G (M := N.dual)
    (by rw [Matroid.dual_dual]; exact ⟨hE,hn⟩)).1

private theorem starRefinement_aux_readNew
    (h1 : Seed.SP E (fun _ ↦ .rat 1)) (hw : Seed.SP E (fun i ↦ .idx (b i).edges))
    (h : Seed.SP E (fun i ↦ .list .idx (bag (b i))))
    (fresh : ∀ i r A, (b i).rep ≠ .matrix r A) :
    Seed.SP E (fun i ↦ starRefinement_aux_info (starRefinement_aux_generate (b i).rep)) := by
  have ex (i) : ∃ (v : ℕ) (G : Polyhedra.Digraph v (b i).edges) (s : Bool),
      (b i).rep = if s then .cographic v G else .graphic v G := by
    cases he : (b i).rep with
    | graphic v G => exact ⟨v,G,false,rfl⟩
    | cographic v G => exact ⟨v,G,true,rfl⟩
    | matrix r A => exact (fresh i _ _ he).elim
  choose v g s hs using ex
  let tag := fun i ↦ if s i then 2 else 1
  let d := fun i ↦ starRefinement_aux_generate (b i).rep
  have mat : Seed.SP E (fun i ↦ .list .idx (blockData (table (d i).A))) := by
    have a := starRefinement_aux_augmented (b := b) (ys := fun _ ↦ [])
      (h.congr fun _ ↦ by rw [List.append_nil])
    refine a.congr fun i ↦ ?_
    rw [starRefinement_aux_extra (g i) _ _ (hs i)]
    dsimp only [d]
    rw [hs i]
    cases s i <;> rfl
  have code := starRefinement_aux_readMatrix h1 hw mat (fun i ↦ by
    unfold d
    rw [hs i]
    cases s i
    · exact Polyhedra.incidence_tu _
    · exact starRefinement_aux_tuBlock _)
  have graph : Seed.SP E (fun i ↦ .list .idx (graphData (tag i) (g i))) := by
    refine (starRefinement_aux_lift body_fast h).congr fun i ↦ ?_
    have he := body_at (b i) []
    rw [List.append_nil,List.append_nil] at he
    rw [he,hs i]
    unfold tag
    cases s i <;> rfl
  refine (code.both (starRefinement_aux_decodeGraph hw graph)).congr fun i ↦ ?_
  dsimp only [d,tag]
  rw [hs i]
  cases s i <;> rfl

private theorem starRefinement_aux_readPrefix
    (h : Seed.SP E (fun i ↦ .list .idx (bag (b i)))) :
    Seed.SP E (fun i ↦ .idx (b i).id) ∧ Seed.SP E (fun i ↦ .idx (b i).edges) ∧
    Seed.SP E (fun i ↦ .vec (b i).edges fun j ↦ .idx ((b i).label j)) ∧
    Seed.SP E (fun i ↦ .vec (b i).edges fun j ↦ .bit ((b i).neg j)) := by
  simp only [bag,LaminarTrees.Data.prefixData,List.length_ofFn,List.cons_append,
    List.nil_append,List.append_assoc] at h
  obtain ⟨hid,h⟩ := starRefinement_aux_uncons h
  obtain ⟨hw,h⟩ := starRefinement_aux_uncons h
  obtain ⟨lab,h⟩ := starRefinement_aux_slice h (hw.congr fun _ ↦ by simp [numbers])
  have sg := (starRefinement_aux_slice h (hw.congr fun _ ↦ by simp [flags])).1
  refine ⟨hid,hw,(starRefinement_aux_unnums lab).congr ?_,hw.vec ?_⟩
  · intro i
    apply Value.vec_eq (by simp)
    intro j k he
    simp [he]
  · intro D l j
    refine (((sg.pull l).graphRealization_aux_listAt j (Seed.Run.zero D)).eq
      (Seed.Run.const D 2)).congr fun i ↦ ?_
    simp [flags,i.2.isLt]

private theorem starRefinement_aux_readInfo {S : Ω → SignedTree} {n : Ω → ℕ}
    (h1 : Seed.SP E (fun _ ↦ .rat 1))
    (h : Seed.SP E (fun u ↦ .list Bag.encode (S u).bags)) (hs : ∀ u, (S u).Valid (n u) false)
    (hb : Seed.SP E (fun u ↦ .list .idx (bag (b u))))
    (hu : ∀ u r A, (b u).rep = .matrix r A → starRefinement_aux_keep (S u) (b u)) :
    Seed.SP E (fun u ↦ starRefinement_aux_info (starRefinement_aux_dataOf (S u) (b u))) := by
  have matrices (u) (r) (A) (e : (b u).rep = .matrix r A) : TU A := by
    have mem : b u ∈ (starRefinement_aux_tree (S u)).bags := List.mem_map.mpr (hu u r A e)
    exact starRefinement_aux_sourceTU (hs u) _ mem _ _ e
  apply (starRefinement_aux_isOld h hs hb matrices).branch
  · let lift := Seed.liftOn E (fun u ↦ starRefinement_aux_keep (S u) (b u))
    exact starRefinement_aux_readOld (Ω := {u // starRefinement_aux_keep (S u) (b u)})
      (S := fun i ↦ S i.val) (b := fun i ↦ b i.val) (n := fun i ↦ n i.val) (h.pull lift)
      (fun i ↦ hs i.val) (hb.pull lift) (fun i ↦ matrices i.val) fun i ↦ i.2
  · let lift := Seed.liftOn E (fun u ↦ ¬ starRefinement_aux_keep (S u) (b u))
    refine (starRefinement_aux_readNew (Ω := {u // ¬ starRefinement_aux_keep (S u) (b u)})
      (b := fun i ↦ b i.val) (h1.pull lift)
      ((starRefinement_aux_readPrefix hb).2.1.pull lift) (hb.pull lift)
      (fun i r A e ↦ i.2 (hu _ _ _ e))).congr fun i ↦ ?_
    rw [starRefinement_aux_dataOf,dite_eq_right i.2]

end StarRecords

section StarAlgorithm

open LaminarTrees.Extra
open LaminarTrees.Data (bag)
open LaminarTrees.Machine (edgeData edge)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : Ω → SignedTree}
  {T : Ω → StarRefinement.SumTree}

private theorem starRefinement_aux_readBag {b : Ω → StarRefinement.Bag}
    (h1 : Seed.SP E (fun _ ↦ .rat 1))
    (h : Seed.SP E (fun i ↦ (S i).encode (n i))) (hs : ∀ u, (S u).Valid (n u) false)
    (hl : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal
      ((T i).links.map starRefinement_aux_back)))
    (hb : Seed.SP E (fun u ↦ .list .idx (bag (b u))))
    (hu : ∀ u r A, (b u).rep = .matrix r A → starRefinement_aux_keep (S u) (b u)) :
    Seed.SP E (fun u ↦ (starRefinement_aux_materialize (S u) (T u) (b u)).encode) := by
  have info := starRefinement_aux_readInfo (S := S) h1 h.snd.fst hs hb hu
  obtain ⟨hid,hw,lab,neg⟩ := starRefinement_aux_readPrefix hb
  have slots : Seed.SP E (fun u ↦ .vec (b u).edges fun j ↦ .pair
      (.idx ((b u).label j)) (.bit (starRefinement_aux_neg (S u) (T u) (b u) j))) := by
    refine hw.vec ?_
    intro D l hj
    have label := (lab.pull l).get (i := fun i ↦ i.2) hj
    have flip := starRefinement_aux_signCode (Ω := Steps fun i ↦ (b i).edges) (E := D)
      (id := fun i ↦ (b i.1).id) (a := fun i ↦ (b i.1).label i.2) (S := fun i ↦ S i.1) (ls := fun i ↦ (T i.1).links)
      (h.snd.fst.pull l) (h.snd.snd.pull l) (hl.pull l) (hid.pull l) label
    have bit := (neg.pull l).get (i := fun i ↦ i.2) hj
    refine label.both ((bit.holds.ite flip.not flip).congr fun i ↦ ?_)
    simp only [starRefinement_aux_neg]
    cases (b i.1).neg i.2 <;> simp
  refine ((hid.both info.fst).both (slots.both info.snd)).congr fun i ↦ ?_
  simp only [starRefinement_aux_materialize,Bag.encode]
  cases (starRefinement_aux_dataOf (S i) (b i)).kind <;> rfl

theorem starRefinement_aux_readTree
    (h1 : Seed.SP E (fun _ ↦ .rat 1))
    (h : Seed.SP E (fun i ↦ (S i).encode (n i))) (hs : ∀ u, (S u).Valid (n u) false)
    (fields : Seed.SP E (fun i ↦ .list .idx (LaminarTrees.Star.answer (n i) (T i))))
    (output : ∀ i, StarRefinement.StarOutput (starRefinement_aux_tree (S i)) (T i)) :
    Seed.SP E (fun i ↦ (starRefinement_aux_out (S i) (T i)).encode (n i)) := by
  simp only [LaminarTrees.Star.answer,List.cons_append,List.nil_append] at fields
  obtain ⟨hn,fields⟩ := starRefinement_aux_uncons fields
  obtain ⟨nb,fields⟩ := starRefinement_aux_uncons fields
  obtain ⟨nl,fields⟩ := starRefinement_aux_uncons fields
  let tail := fun i ↦ (T i).links.flatMap (edgeData ∘ edge)
  have linkFields : Seed.SP E (fun i ↦ .list .idx (tail i)) :=
    (starRefinement_aux_liftAt (f := fun p ↦ nth p.1 p.2) nth_pair fields nb).congr
      fun i ↦ by rw [starRefinement_aux_lastBag]
  have links := starRefinement_aux_readLinks (ls := fun i ↦ (T i).links) linkFields nl
  have bags : Seed.SP E (fun i ↦ .list (fun b ↦ (starRefinement_aux_materialize (S i) (T i) b).encode)
      (T i).bags) := by
    refine nb.vec ?_
    intro D l hi
    let b := fun i : Steps (fun u ↦ (T u).bags.length) ↦ (T i.1).bags.get i.2
    choose ys eq using fun i : Steps (fun u ↦ (T u).bags.length) ↦
      nth_at (T i.1).bags (tail i.1) i.2
    have body : Seed.SP D (fun i ↦ .list .idx (bag (b i) ++ ys i)) :=
      (starRefinement_aux_liftAt (f := fun p ↦ nth p.1 p.2) nth_pair
        (fields.pull l) hi).congr fun i ↦ by rw [eq]
    have rest : Seed.SP D (fun i ↦ .list .idx (ys i)) :=
      (starRefinement_aux_lift advance_fast body).congr fun i ↦ by rw [advance_at]
    have raw := (starRefinement_aux_slice body
      ((body.len.sub rest.len).congr fun i ↦ by simp)).1
    refine starRefinement_aux_readBag (Ω := Steps fun i ↦ (T i).bags.length) (E := D) (b := b)
      (n := fun i ↦ n i.1) (S := fun i ↦ S i.1) (T := fun i ↦ T i.1)
      (h1.pull l) (h.pull l) (fun i ↦ hs i.1) (links.pull l) raw ?_
    intro i r A he
    have old := (output i.1).2 (b i) (List.get_mem ..)
    rw [he] at old
    exact List.mem_map.mp old
  refine (hn.both (bags.both links)).congr fun i ↦ ?_
  change Value.pair _ (Value.pair _ _) = Value.pair _ (Value.pair
    (.list Bag.encode ((T i).bags.map (starRefinement_aux_materialize (S i) (T i)))) _)
  rw [Value.list_map Bag.encode]
  rfl

structure starRefinement_aux_instance where
  n : ℕ
  S : SignedTree
  valid : S.Valid n false

private theorem starRefinement_aux_flatKeys {x : Ω → List (List ℕ)}
    (h : Seed.SP E (fun u ↦ .list (.list .idx) (x u))) :
    Seed.SP E (fun u ↦ .list .idx (x u).flatten) := by
  refine h.scan (g := fun _ t ↦ .list .idx t.flatten) (Seed.Run.nil E (fun _ ↦ .idx))
    ⟨?_,?_⟩ (fun _ _ _ _ ha ht ↦ ha.append ht)
  · have aux {l : List (List ℕ)} {m : ℕ} (hh : ∀ a ∈ l, a.length ≤ m) :
        l.flatten.length ≤ l.length * m := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have := ih fun b hb ↦ hh b (List.mem_cons_of_mem _ hb)
        have := hh a List.mem_cons_self
        omega
    have b := h.len.idx_time.mul h.words
    refine ((((b.mul h.words).add b).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    let l := (x i.1).drop ((x i.1).length - i.2.val)
    let m := (Value.list (.list .idx) (x i.1)).words
    have bound (a : List ℕ) (ha : a ∈ l) : (Value.list .idx a).words ≤ m :=
      (Value.list_mem (enc := .list .idx) (List.mem_of_mem_drop ha)).1
    have len : l.flatten.length ≤ (x i.1).length * m := by
      refine (aux (m := m) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro a ha
        exact le_trans (by simp only [Value.list, Value.words]; omega) (bound a ha)
      · simp [l]
    refine (Value.list_words (xs := l.flatten) (enc := .idx) (w := m) ?_).trans
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right m len) len) le_rfl)
    intro a ha
    obtain ⟨t,ht,hat⟩ := List.mem_flatten.mp ha
    exact (Value.list_mem (enc := .idx) hat).1.trans (bound t ht)
  · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦ Value.list_width fun _ _ ↦ le_rfl

private theorem starRefinement_aux_positions {old cur : Ω → List ℕ}
    (ho : Seed.SP E (fun u ↦ .list .idx (old u)))
    (hc : Seed.SP E (fun u ↦ .list .idx (cur u))) :
    Seed.SP E (fun u ↦ .list .idx (old u ++ (cur u).filter (fun i ↦ i ∉ old u))) := by
  let f := fun u i ↦ if i ∈ old u then [] else [i]
  have h := hc.listMap (f := f) (d := fun _ ↦ .list .idx) (by
    intro D l hi
    have test := ((ho.pull l).len.any (R := fun i j ↦ (old i.1).get j =
        (cur i.1).get i.2) (fun F k j ↦
      ((ho.pull (k.trans l)).listGet (i := fun v ↦ v.2) j).eq (hi.pull k))).iff
        (B := fun i ↦ (cur i.1).get i.2 ∈ old i.1) fun _ ↦ List.mem_iff_get.symm
    have one := Seed.Run.singleton (E := D) (e := fun _ ↦ .idx)
      (a := fun i ↦ (cur i.1).get i.2) hi
    refine (test.ite (Seed.Run.nil D (fun _ ↦ .idx)) one).congr fun i ↦ ?_
    unfold f
    split <;> rfl)
  refine (ho.append (starRefinement_aux_flatKeys h)).congr fun u ↦ ?_
  have aux (xs : List ℕ) :
      (xs.map (f u)).flatten = xs.filter (fun i ↦ i ∉ old u) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ∈ old u <;> simp [ih,f,hx]
  rw [aux]

private theorem starRefinement_aux_index {l : Ω → List ℕ} {a : Ω → ℕ}
    (h : Seed.SP E (fun u ↦ .list .idx (l u)))
    (ha : Seed.SP E (fun u ↦ .idx (a u))) :
    Seed.SP E (fun u ↦ .idx ((l u).idxOf (a u))) := by
  refine h.scan (g := fun u ys ↦ .idx (ys.idxOf (a u))) (Seed.Run.zero E) ⟨?_,.const 0⟩ ?_
  · apply ((h.len.idx_time.pull Sigma.fst).add (.const 1)).mono
    intro i
    simp only [Value.words]
    exact Nat.add_le_add_right (List.idxOf_le_length.trans (by rw [List.length_drop]; exact Nat.sub_le ..)) _
  · intro D k b ys hb hy
    refine ((hb.eq (ha.pull k)).ite (Seed.Run.zero D) (hy.add (Seed.Run.one D))).congr fun i ↦ ?_
    by_cases hi : b i = a i.1
    · simp [hi]
    · simp [hi,List.idxOf_cons_ne]

private theorem starRefinement_aux_indexKey {l : Ω → List ℕ} {a : Ω → ℕ}
    (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (h : Seed.SP E (fun u ↦ .list .idx (l u)))
    (ha : Seed.SP E (fun u ↦ .idx (a u))) :
    Seed.SP E (fun u ↦ .idx (if a u < n u then a u else n u + (l u).idxOf (a u))) := by
  refine ((ha.lt hn).ite ha (hn.add (starRefinement_aux_index h ha))).congr fun u ↦ ?_
  split <;> rfl

private theorem starRefinement_aux_lists
    (h : Seed.SP E (fun i ↦ (S i).encode (n i))) :
    Seed.SP E (fun i ↦ .list .idx ((S i).bags.map Bag.id)) ∧
    Seed.SP E (fun i ↦ .list .idx ((S i).links.map Link.id)) ∧
    Seed.SP E (fun i ↦ .list .idx ((S i).links.flatMap Link.keys)) := by
  have b : Seed.SP E (fun i ↦ .list Bag.encode (S i).bags) := h.snd.fst
  have l : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal (S i).links) := h.snd.snd
  refine ⟨b.listMap (f := fun _ ↦ Bag.id) (d := fun _ ↦ .idx) (fun _ _ a ↦ a.fst.fst),
    l.listMap (f := fun _ ↦ Link.id) (d := fun _ ↦ .idx) (fun _ _ a ↦ a.fst.fst),?_⟩
  have keys := l.listMap (f := fun _ ↦ Link.keys) (d := fun _ ↦ .list .idx) (fun _ _ a ↦ a.snd)
  exact (starRefinement_aux_flatKeys keys).congr fun i ↦ by rw [List.flatMap_def]

private theorem starRefinement_aux_numberBag {x : Ω → Bag} {b k : Ω → List ℕ}
    (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (hb : Seed.SP E (fun u ↦ .list .idx (b u))) (hk : Seed.SP E (fun u ↦ .list .idx (k u)))
    (hx : Seed.SP E (fun u ↦ (x u).encode)) :
    Seed.SP E (fun u ↦ ({x u with
      id := (b u).idxOf (x u).id
      label := (fun a ↦ if a < n u then a else n u + (k u).idxOf a) ∘ (x u).label} : Bag).encode) := by
  have id := starRefinement_aux_index hb hx.fst.fst
  have slots := hx.snd.fst
  have entries : Seed.SP E (fun u ↦ .vec (x u).cols (fun i ↦ .pair
      (.idx (if (x u).label i < n u then (x u).label i else n u + (k u).idxOf ((x u).label i)))
      (.bit ((x u).neg i)))) := by
    refine slots.len.vec ?_
    intro D l i
    have cell := (slots.pull l).get (i := fun j ↦ j.2) i
    exact (starRefinement_aux_indexKey (hn.pull l) (hk.pull l) cell.fst).both cell.snd
  refine ((id.both hx.fst.snd).both (entries.both hx.snd.snd)).congr fun i ↦ ?_
  simp only [Bag.encode]
  cases (x i).kind <;> rfl

private theorem starRefinement_aux_numberLink {x : Ω → Link} {b l k : Ω → List ℕ}
    (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (hb : Seed.SP E (fun u ↦ .list .idx (b u))) (hl : Seed.SP E (fun u ↦ .list .idx (l u)))
    (hk : Seed.SP E (fun u ↦ .list .idx (k u)))
    (hx : Seed.SP E (fun u ↦ starRefinement_aux_linkVal (x u))) :
    Seed.SP E (fun u ↦ starRefinement_aux_linkVal
      ⟨(l u).idxOf (x u).id,(b u).idxOf (x u).left,(b u).idxOf (x u).right,
        (x u).keys.map (fun a ↦ if a < n u then a else n u + (k u).idxOf a)⟩) := by
  have keys : Seed.SP E (fun u ↦ .list .idx (x u).keys) := hx.snd
  have ids := (starRefinement_aux_index hl hx.fst.fst).both
    ((starRefinement_aux_index hb hx.fst.snd.fst).both (starRefinement_aux_index hb hx.fst.snd.snd))
  exact ids.both (keys.listMap (d := fun _ ↦ .idx)
    (f := fun u a ↦ if a < n u then a else n u + (k u).idxOf a)
    (fun _ r a ↦ starRefinement_aux_indexKey (hn.pull r) (hk.pull r) a))

theorem starRefinement_aux_compact {U : Ω → SignedTree}
    (h : Seed.SP E (fun i ↦ (S i).encode (n i)))
    (g : Seed.SP E (fun i ↦ (U i).encode (n i))) :
    Seed.SP E (fun i ↦ (S i).compactEncoding (n i) (U i)) := by
  obtain ⟨b,l,k⟩ := starRefinement_aux_lists (S := S) h
  obtain ⟨b',l',k'⟩ := starRefinement_aux_lists (S := U) g
  have hb := starRefinement_aux_positions b b'
  have hl := starRefinement_aux_positions l l'
  have hk := starRefinement_aux_positions k k'
  have bs : Seed.SP E (fun i ↦ .list Bag.encode (U i).bags) := g.snd.fst
  have ls : Seed.SP E (fun i ↦ .list starRefinement_aux_linkVal (U i).links) := g.snd.snd
  let bagIds := fun i ↦ (S i).bags.map Bag.id ++
    ((U i).bags.map Bag.id).filter (fun j ↦ j ∉ (S i).bags.map Bag.id)
  let linkIds := fun i ↦ (S i).links.map Link.id ++
    ((U i).links.map Link.id).filter (fun j ↦ j ∉ (S i).links.map Link.id)
  let keys := fun i ↦ (S i).links.flatMap Link.keys ++
    ((U i).links.flatMap Link.keys).filter (fun j ↦ j ∉ (S i).links.flatMap Link.keys)
  let label := fun i a ↦ if a < n i then a else n i + (keys i).idxOf a
  have bags := bs.listMap (d := fun _ ↦ Bag.encode)
    (f := fun i b ↦ {b with id := (bagIds i).idxOf b.id, label := label i ∘ b.label})
    (fun D r x ↦ starRefinement_aux_numberBag (E := D)
      (x := fun i ↦ (U i.1).bags.get i.2) (h.fst.pull r) (hb.pull r) (hk.pull r) x)
  have links := ls.listMap (d := fun _ ↦ starRefinement_aux_linkVal)
    (f := fun i l ↦ ⟨(linkIds i).idxOf l.id,(bagIds i).idxOf l.left,
      (bagIds i).idxOf l.right,l.keys.map (label i)⟩)
    (fun D r x ↦ starRefinement_aux_numberLink (E := D)
      (x := fun i ↦ (U i.1).links.get i.2) (h.fst.pull r) (hb.pull r) (hl.pull r) (hk.pull r) x)
  exact h.fst.both (bags.both links)

private theorem starRefinement_aux_vecWords {m : ℕ} {v : Fin m → Value} {d : ℕ}
    (hm : m ≤ d) (hv : ∀ i, (v i).words ≤ 3*d+11) :
    (Value.vec m v).words ≤ 3*d^2 + 12*d + 1 := by
  simp only [Value.words]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  nlinarith [Nat.mul_le_mul_right (3*d+11) hm]

private theorem starRefinement_aux_graphWords {m v d : ℕ} {a c : Fin m → Fin v}
    (hm : m ≤ d) (hv : v ≤ d) :
    (graphInput a c).words ≤ 6*d^2 + 25*d + 5 := by
  have h (f : Fin m → Fin v) := starRefinement_aux_vecWords
    (v := fun i ↦ .idx (f i).val) hm (fun i ↦ by
      have := (f i).isLt
      simp only [Value.words]; omega)
  have h1 := h a
  have h2 := h c
  unfold graphInput
  change v + 1 + ((Value.vec m fun i ↦ .idx (a i).val).words +
    (Value.vec m fun i ↦ .idx (c i).val).words + 1) + 1 ≤ _
  omega

private def starRefinement_aux_displaySize (b : Bag) :=
  b.rows + b.cols + match b.kind with
    | .graphic v _ | .cographic v _ => v
    | .sporadic _ => 0

private theorem starRefinement_aux_displayWords {b : Bag} {d : ℕ}
    (h : starRefinement_aux_displaySize b ≤ d) (hi : b.id ≤ 2*d)
    (hl : ∀ i, b.label i ≤ 3*d) :
    b.encode.words ≤ 12*d^2 + 60*d + 20 := by
  have dim : b.rows + b.cols ≤ d := (Nat.le_add_right ..).trans h
  have mx : (Value.integerMatrix b.A).words ≤ 2*d^2 + 2*d + 1 := by
    simp [Value.integerMatrix,Value.integerVector,Value.rats,Value.words]
    nlinarith [show b.rows * b.cols ≤ d * d from Nat.mul_le_mul (by omega) (by omega)]
  have marks := starRefinement_aux_vecWords (v := fun i ↦
    .pair (.idx (b.label i)) (.bit (b.neg i))) (d := d) (by omega) (fun i ↦ by
      have := hl i
      simp only [Value.words]; omega)
  let display := match b.kind with
    | .graphic _ G => Value.pair (.idx 1) (graphInput G.tail G.head)
    | .cographic _ G => Value.pair (.idx 2) (graphInput G.tail G.head)
    | .sporadic cls => Value.pair (.idx 3) (.vec b.cols fun i ↦ .idx (cls i).val)
  have hd : display.words ≤ 6*d^2+25*d+10 := by
    unfold display
    unfold starRefinement_aux_displaySize at h
    cases he : b.kind with
    | graphic v G | cographic v G =>
      rw [he] at h
      simp only at h
      have hg := starRefinement_aux_graphWords (a := G.tail) (c := G.head) (d := d)
        (by omega) (by omega)
      first
      | change 2 + (graphInput G.tail G.head).words + 1 ≤ _
      | change 3 + (graphInput G.tail G.head).words + 1 ≤ _
      omega
    | sporadic cls =>
      have lab := starRefinement_aux_vecWords (v := fun i ↦ .idx (cls i).val)
        (d := d) (by omega) (fun i ↦ by have := (cls i).isLt; simp only [Value.words]; omega)
      change 4 + (Value.vec b.cols fun i ↦ .idx (cls i).val).words + 1 ≤ _
      omega
  change (b.id+1+(Value.integerMatrix b.A).words+1) +
    ((Value.vec b.cols fun i ↦ .pair (.idx (b.label i)) (.bit (b.neg i))).words + display.words + 1) + 1 ≤ _
  omega

private theorem starRefinement_aux_keyWords {l : Link} {d : ℕ}
    (hi : l.id ≤ 2*d) (hl : l.left ≤ 2*d) (hr : l.right ≤ 2*d)
    (hc : l.keys.length ≤ d) (hk : ∀ a ∈ l.keys, a ≤ 3*d) :
    (starRefinement_aux_linkVal l).words ≤ 12*d^2 + 60*d + 20 := by
  have keys := starRefinement_aux_vecWords (v := fun i ↦ .idx (l.keys.get i)) hc
    (fun i ↦ by have := hk _ (l.keys.get_mem i); simp only [Value.words]; omega)
  change (l.id+1+(l.left+1+(l.right+1)+1)+1) + (Value.vec l.keys.length
    fun i ↦ .idx (l.keys.get i)).words + 1 ≤ _
  omega

private theorem starRefinement_aux_sumBound {xs : List ℕ} {a : ℕ} (h : a ∈ xs) :
    a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (by simp)

theorem starRefinement_aux_numberBound (S : SignedTree) (n : ℕ) :
    (S.compactEncoding n S).words ≤ 200*(S.inputSize n + 1)^3 := by
  let d := S.inputSize n
  let w := 12*d^2+60*d+20
  have h : n + S.bags.length + S.links.length + (S.links.flatMap Link.keys).length +
      (S.bags.map starRefinement_aux_displaySize).sum = d := rfl
  let idx := fun xs : List ℕ ↦ (xs ++ xs.filter (fun i ↦ i ∉ xs)).idxOf
  have lim (xs : List ℕ) (hl : xs.length ≤ d) (i : ℕ) : idx xs i ≤ 2*d := by
    apply List.idxOf_le_length.trans
    rw [List.length_append]
    have := List.length_filter_le (fun i ↦ decide (i ∉ xs)) xs
    omega
  let b := idx (S.bags.map Bag.id)
  let l := idx (S.links.map Link.id)
  let k := fun a ↦ if a < n then a else n + idx (S.links.flatMap Link.keys) a
  let bs := S.bags.map fun x ↦ {x with id := b x.id, label := k ∘ x.label}
  let ls := S.links.map fun y ↦ (⟨l y.id,b y.left,b y.right,y.keys.map k⟩ : Link)
  have hb (i) : b i ≤ 2*d := lim _ (by rw [List.length_map]; omega) i
  have hl (i) : l i ≤ 2*d := lim _ (by rw [List.length_map]; omega) i
  have hk (i) : k i ≤ 3*d := by
    have := lim (S.links.flatMap Link.keys) (by omega) i
    unfold k
    split <;> omega
  have bags : (Value.list Bag.encode bs).words ≤ d*w+d+1 := by
    have bl : bs.length ≤ d := by simp only [bs,List.length_map]; omega
    apply (Value.list_words (w := w) ?_).trans
    · gcongr
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    have := starRefinement_aux_sumBound
      (List.mem_map_of_mem (f := starRefinement_aux_displaySize) hx)
    exact starRefinement_aux_displayWords (d := d)
      (by
        have le : starRefinement_aux_displaySize x ≤ d := by omega
        simp only [starRefinement_aux_displaySize] at le ⊢
        cases hxk : x.kind <;> rw [hxk] at le <;> exact le) (hb _) fun _ ↦ hk _
  have links : (Value.list starRefinement_aux_linkVal ls).words ≤ d*w+d+1 := by
    have ll : ls.length ≤ d := by simp only [ls,List.length_map]; omega
    apply (Value.list_words (w := w) ?_).trans
    · gcongr
    intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have len : y.keys.length ≤ (S.links.flatMap Link.keys).length := by
      rw [List.length_flatMap]
      exact starRefinement_aux_sumBound
        (List.mem_map_of_mem (f := fun x : Link ↦ x.keys.length) hy)
    refine starRefinement_aux_keyWords (d := d) (hl _) (hb _) (hb _)
      (by dsimp; rw [List.length_map]; omega) ?_
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact hk i
  change n + 1 + ((Value.list Bag.encode bs).words +
    (Value.list starRefinement_aux_linkVal ls).words + 1) + 1 ≤ 200*(d+1)^3
  have hd : n ≤ d := by omega
  dsimp only [w] at bags links
  nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)]

end StarAlgorithm

section StarNames

open Set

variable {n : ℕ} {O T U : SignedTree} {x : Bag} {y : Link}

/-- The three independent name spaces. Real elements stay fixed. -/
structure starRefinement_aux_names (n : ℕ) where
  bags : Equiv.Perm ℕ
  links : Equiv.Perm ℕ
  keys : Equiv.Perm ℕ
  fixed : ∀ i, i < n → keys i = i

private theorem starRefinement_aux_extend (l : List ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    ∃ p : Equiv.Perm ℕ, ∀ x ∈ l, p x = f x := by
  induction l with
  | nil => exact ⟨Equiv.refl _,by simp⟩
  | cons a l ih =>
    obtain ⟨p,hp⟩ := ih fun x hx y hy ↦
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    refine ⟨p.trans (Equiv.swap (p a) (f a)),?_⟩
    intro x hx
    by_cases ha : x = a
    · simp [ha]
    have hx' := (List.mem_cons.mp hx).resolve_left ha
    have hne : p x ≠ f a := by
      rw [hp x hx']
      exact fun he ↦ ha (h x hx a List.mem_cons_self he)
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (p.injective.ne ha) hne,hp _ hx']

private theorem starRefinement_aux_rankNames (l : List ℕ)
    (h : ∀ a ∈ l, n ≤ a) :
    ∃ p : Equiv.Perm ℕ, (∀ i, i < n → p i = i) ∧ ∀ i ∈ l, p i = n + l.idxOf i := by
  let f := fun a ↦ if a < n then a else n + l.idxOf a
  have inj : ∀ x ∈ List.range n ++ l, ∀ y ∈ List.range n ++ l, f x = f y → x = y := by
    intro x hx y _ eq
    unfold f at eq
    split at eq <;> split at eq
    · assumption
    · omega
    · omega
    · exact (List.idxOf_inj ((List.mem_append.mp hx).resolve_left (by simp; omega))).mp
        (Nat.add_left_cancel eq)
  obtain ⟨p,hp⟩ := starRefinement_aux_extend _ f inj
  refine ⟨p,fun i hi ↦ (hp i (List.mem_append_left _ (List.mem_range.mpr hi))).trans
    (ite_eq_left hi),fun i hi ↦ (hp i (List.mem_append_right _ hi)).trans (ite_eq_right
      (not_lt.mpr (h _ hi)))⟩

variable (p : starRefinement_aux_names n)

def starRefinement_aux_inv : starRefinement_aux_names n :=
  ⟨p.bags.symm,p.links.symm,p.keys.symm,fun i h ↦ p.keys.symm_apply_eq.mpr (p.fixed i h).symm⟩

private theorem starRefinement_aux_realKey (a : ℕ) : p.keys a < n ↔ a < n := by
  constructor
  · intro h
    have e := p.keys.injective (p.fixed _ h)
    exact e ▸ h
  · intro h
    rwa [p.fixed _ h]

private def starRefinement_aux_nameBag (b : Bag) : Bag :=
  {b with id := p.bags b.id, label := p.keys ∘ b.label}

private def starRefinement_aux_nameLink (l : Link) : Link :=
  ⟨p.links l.id,p.bags l.left,p.bags l.right,l.keys.map p.keys⟩

def starRefinement_aux_nameTree (S : SignedTree) : SignedTree :=
  ⟨S.bags.map (starRefinement_aux_nameBag p), S.links.map (starRefinement_aux_nameLink p)⟩

theorem starRefinement_aux_renameInput (hs : O.Labelled n) :
    ∃ p : starRefinement_aux_names n, (starRefinement_aux_nameTree p O).encode n =
      O.compactEncoding n O := by
  obtain ⟨b,_,hb⟩ := starRefinement_aux_rankNames (n := 0) (O.bags.map Bag.id) (by simp)
  obtain ⟨l,_,hl⟩ := starRefinement_aux_rankNames (n := 0) (O.links.map Link.id) (by simp)
  obtain ⟨k,hfix,hk⟩ := starRefinement_aux_rankNames (n := n) (O.links.flatMap Link.keys)
    (by
      intro a ha
      obtain ⟨j,hj,haj⟩ := List.mem_flatMap.mp ha
      exact hs.2.2.2.2.2.2.2.2.1 j hj a haj)
  let p : starRefinement_aux_names n := ⟨b,l,k,hfix⟩
  let index := fun xs : List ℕ ↦ (xs ++ xs.filter (fun i ↦ i ∉ xs)).idxOf
  let label := fun a ↦ if a < n then a else n + index (O.links.flatMap Link.keys) a
  have bags (i) (hi : i ∈ O.bags.map Bag.id) : p.bags i = index (O.bags.map Bag.id) i := by
    unfold index
    rw [List.idxOf_append_of_mem hi]
    exact (hb _ hi).trans (Nat.zero_add _)
  have keys (i) (hi : i ∈ O.links.flatMap Link.keys) : p.keys i = label i := by
    obtain ⟨j,hj,hij⟩ := List.mem_flatMap.mp hi
    have hn := hs.2.2.2.2.2.2.2.2.1 j hj i hij
    unfold label index
    rw [ite_eq_right (not_lt.mpr hn), List.idxOf_append_of_mem hi]
    exact hk _ hi
  refine ⟨p,congrArg (fun S : SignedTree ↦ S.encode n) ?_⟩
  unfold starRefinement_aux_nameTree
  congr 1
  · apply List.map_congr_left
    intro x hx
    have he : p.keys ∘ x.label = label ∘ x.label := by
      funext i
      by_cases hi : x.label i < n
      · exact (hfix _ hi).trans (ite_eq_left hi).symm
      obtain ⟨j,hj,_,hm⟩ := (hs.2.2.2.2.2.2.2.2.2 x hx _ (le_of_not_gt hi)).mp
        (Set.mem_range_self i)
      exact keys _ (List.mem_flatMap.mpr ⟨j,hj,hm⟩)
    unfold starRefinement_aux_nameBag
    rw [bags _ (List.mem_map_of_mem (f := Bag.id) hx), he]
  · apply List.map_congr_left
    intro j hj
    obtain ⟨h1,h2,_⟩ := hs.2.2.2.2.1 j hj
    have hi := List.mem_map_of_mem (f := Link.id) hj
    have hl' : p.links j.id = index (O.links.map Link.id) j.id := by
      unfold index
      rw [List.idxOf_append_of_mem hi]
      exact (hl _ hi).trans (Nat.zero_add _)
    have hkeys : j.keys.map p.keys = j.keys.map label :=
      List.map_congr_left fun _ hm ↦ keys _ (List.mem_flatMap.mpr ⟨j,hj,hm⟩)
    unfold starRefinement_aux_nameLink
    rw [bags _ h1,bags _ h2,hl',hkeys]

local notation "nBag" => starRefinement_aux_nameBag
local notation "nLink" => starRefinement_aux_nameLink
local notation "nTree" => starRefinement_aux_nameTree
local notation "nInv" => starRefinement_aux_inv

private theorem starRefinement_aux_cancelBag (b : Bag) :
    nBag (nInv p) (nBag p b) = b := by
  simp [starRefinement_aux_nameBag,starRefinement_aux_inv,Function.comp_def]

private theorem starRefinement_aux_cancelLink (l : Link) :
    nLink (nInv p) (nLink p l) = l := by
  simp [starRefinement_aux_nameLink,starRefinement_aux_inv,Function.comp_def]

theorem starRefinement_aux_cancelTree (S : SignedTree) :
    nTree (nInv p) (nTree p S) = S := by
  simp [starRefinement_aux_nameTree,Function.comp_def,starRefinement_aux_cancelBag,
    starRefinement_aux_cancelLink]

private theorem starRefinement_aux_linkInj : Function.Injective (nLink p) :=
  Function.LeftInverse.injective (g := nLink (nInv p)) (starRefinement_aux_cancelLink p)

private theorem starRefinement_aux_membership (a : ℕ) (x : Bag) :
    p.keys a ∈ (nBag p x).labels ↔ a ∈ x.labels := by
  simp [Bag.labels,starRefinement_aux_nameBag,Function.comp_def]

private theorem starRefinement_aux_realMem (i : Fin n) (x : Bag) :
    i.val ∈ (nBag p x).labels ↔ i.val ∈ x.labels := by
  simpa only [p.fixed i i.isLt] using starRefinement_aux_membership p i x

private theorem starRefinement_aux_keyMem (a : ℕ) (y : Link) :
    p.keys a ∈ (nLink p y).D ↔ a ∈ y.D := by
  simp [Link.D,starRefinement_aux_nameLink]

private theorem starRefinement_aux_preimage (x : Bag) (y : Link) :
    (nBag p x).label ⁻¹' (nLink p y).D = x.label ⁻¹' y.D :=
  Set.ext fun i ↦ starRefinement_aux_keyMem p (x.label i) y

private theorem starRefinement_aux_incidence (y : Link) (x : Bag) :
    (nLink p y).atBag (nBag p x) ↔ y.atBag x := by
  simp [Link.atBag,starRefinement_aux_nameLink,starRefinement_aux_nameBag]

private theorem starRefinement_aux_pathMap {ls : List Link} {a b : ℕ} (h : joined ls a b) :
    joined (ls.map (nLink p)) (p.bags a) (p.bags b) := by
  induction h with
  | rel i j h =>
    obtain ⟨l,hl,rfl,rfl⟩ := h
    exact .rel _ _ ⟨_,List.mem_map_of_mem (f := nLink p) hl,rfl,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

private theorem starRefinement_aux_pathIff (ls : List Link) (a b : ℕ) :
    joined (ls.map (nLink p)) (p.bags a) (p.bags b) ↔ joined ls a b := by
  refine ⟨fun h ↦ ?_,starRefinement_aux_pathMap p⟩
  have j := starRefinement_aux_pathMap (nInv p) h
  simp only [List.map_map,Function.comp_def,starRefinement_aux_cancelLink] at j
  simpa [starRefinement_aux_inv] using j

private theorem starRefinement_aux_shortPath (ls : List Link) (j : Link) (a b : ℕ) :
    joined ((ls.map (nLink p)).filter fun l ↦ l.id != (nLink p j).id)
      (p.bags a) (p.bags b) ↔ joined (ls.filter fun l ↦ l.id != j.id) a b := by
  rw [List.filter_map]
  have he : (fun l ↦ (nLink p l).id != (nLink p j).id) = (fun l : Link ↦ l.id != j.id) := by
    funext l
    apply Bool.eq_iff_iff.mpr
    simp [starRefinement_aux_nameLink]
  simp only [Function.comp_def,he,starRefinement_aux_pathIff]

private theorem starRefinement_aux_bagIds (S : SignedTree) :
    (nTree p S).bags.map Bag.id = (S.bags.map Bag.id).map p.bags := by
  simp only [starRefinement_aux_nameTree,List.map_map]
  rfl

private theorem starRefinement_aux_linkIds (S : SignedTree) :
    (nTree p S).links.map Link.id = (S.links.map Link.id).map p.links := by
  simp only [starRefinement_aux_nameTree,List.map_map]
  rfl

private theorem starRefinement_aux_keyIds (S : SignedTree) :
    (nTree p S).links.flatMap Link.keys = (S.links.flatMap Link.keys).map p.keys := by
  simp only [starRefinement_aux_nameTree,List.flatMap_map,List.map_flatMap]
  rfl

private theorem starRefinement_aux_nameLabelled (h : O.Labelled n) :
    (nTree p O).Labelled n := by
  obtain ⟨ne,bags,links,path,ends,slots,real,keys,big,iff⟩ := h
  unfold SignedTree.Labelled
  dsimp only
  rw [starRefinement_aux_bagIds,starRefinement_aux_linkIds,starRefinement_aux_keyIds]
  refine ⟨by simpa using ne, bags.map p.bags.injective,links.map p.links.injective,?_,?_,?_,?_,
    keys.map p.keys.injective,?_,?_⟩
  · intro v hv w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    exact starRefinement_aux_pathMap p (path a ha b hb)
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,b,c⟩ := ends l hl
    exact ⟨List.mem_map_of_mem a,List.mem_map_of_mem b,
      fun e ↦ c ((starRefinement_aux_shortPath p O.links l l.left l.right).mp e)⟩
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hi,hs⟩ := slots b hb
    exact ⟨p.keys.injective.comp hi,fun i h ↦ hs i ((starRefinement_aux_realKey p _).mp h)⟩
  · intro i
    obtain ⟨b,⟨hb,hm⟩,hu⟩ := real i
    refine ⟨nBag p b,⟨List.mem_map_of_mem hb,(starRefinement_aux_realMem p i b).mpr hm⟩,?_⟩
    rintro v ⟨hv,hi⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact congrArg (nBag p) (hu c ⟨hc,(starRefinement_aux_realMem p i c).mp hi⟩)
  · intro j hj v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show v ∈ l.keys.map p.keys from hv)
    exact le_of_not_gt fun h ↦ (not_lt.mpr (big l hl a ha)) ((starRefinement_aux_realKey p _).mp h)
  · intro v hv z ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,rfl⟩ := p.keys.surjective z
    have hn : n ≤ a := le_of_not_gt fun h ↦ not_lt.mpr ha ((starRefinement_aux_realKey p _).mpr h)
    rw [starRefinement_aux_membership,iff b hb a hn]
    change _ ↔ ∃ j ∈ O.links.map (nLink p), _
    simp only [List.mem_map,exists_exists_and_eq_and,starRefinement_aux_incidence,
      starRefinement_aux_keyMem]

private theorem starRefinement_aux_nameShore (S : SignedTree) (l : Link) (a : ℕ) :
    (nTree p S).shoreSize n (nLink p l) (p.bags a) = S.shoreSize n l a := by
  unfold SignedTree.shoreSize
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq,starRefinement_aux_nameTree,List.mem_map,exists_exists_and_eq_and,
    starRefinement_aux_realMem]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    starRefinement_aux_shortPath p S.links l a x.id

private theorem starRefinement_aux_nameTriangle {l : Link} {b : Bag}
    (h : VirtualTriangle (nTree p O) (nBag p b) (nLink p l)) :
    VirtualTriangle O b l := by
  obtain ⟨hm,ha,hk⟩ := h
  obtain ⟨l',h',eq⟩ := List.mem_map.mp hm
  obtain rfl := starRefinement_aux_linkInj p eq
  exact ⟨h',(starRefinement_aux_incidence p _ _).mp ha,by
    simpa [starRefinement_aux_nameLink] using hk⟩

private theorem starRefinement_aux_nameKind {b : Bag} {M : Matroid (Fin b.cols)} {s : Bool}
    (h : BagKind O b M s) : BagKind (nTree p O) (nBag p b) M s := by
  unfold BagKind at h ⊢
  simp only [starRefinement_aux_nameBag]
  cases he : b.kind with
  | graphic v G =>
    rw [he] at h
    refine ⟨h.1,?_⟩
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl.1
    have H := h.2 j (starRefinement_aux_nameTriangle p hl)
    rwa [← starRefinement_aux_preimage p b j] at H
  | cographic v G =>
    rw [he] at h
    refine ⟨h.1,?_⟩
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl.1
    have H := h.2 j (starRefinement_aux_nameTriangle p hl)
    rwa [← starRefinement_aux_preimage p b j] at H
  | sporadic cls =>
    rw [he] at h
    refine ⟨h.1,h.2.1,?_⟩
    intro l hl ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    simpa [starRefinement_aux_nameLink] using h.2.2 j hj
      ((starRefinement_aux_incidence p j b).mp ha)

theorem starRefinement_aux_nameValid {s : Bool} (hs : O.Valid n s) :
    (nTree p O).Valid n s := by
  refine ⟨starRefinement_aux_nameLabelled p hs.1,?_,?_⟩
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    have h := hs.2.1 l hl
    rw [← starRefinement_aux_nameShore p O l l.left,← starRefinement_aux_nameShore p O l l.right] at h
    simpa [starRefinement_aux_nameLink] using h
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨tu,M,cm,kind,ends⟩ := hs.2.2 b hb
    refine ⟨tu,M,cm,starRefinement_aux_nameKind p kind,?_⟩
    intro j hj hjb
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    have e := ends l hl ((starRefinement_aux_incidence p _ _).mp hjb)
    unfold ProperAt
    rw [starRefinement_aux_preimage]
    exact ⟨e.1,by simpa [starRefinement_aux_nameLink,starRefinement_aux_nameBag] using e.2⟩

private theorem starRefinement_aux_equivIndex (q : Equiv.Perm ℕ) (old cur : List ℕ) (i : ℕ) :
    (old.map q ++ (cur.map q).filter (fun j ↦ j ∉ old.map q)).idxOf (q i) =
      (old ++ cur.filter (fun j ↦ j ∉ old)).idxOf i := by
  have eq : ∀ l : List ℕ, (l.map q).idxOf (q i) = l.idxOf i := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases h : x = i
      · simp [h]
      · simp [List.idxOf_cons_ne,h,ih]
  rw [List.filter_map]
  have f : (fun j ↦ decide (q j ∉ old.map q)) = (fun j ↦ decide (j ∉ old)) := by
    funext j
    simp
  simp only [Function.comp_def,f,← List.map_append,eq]

theorem starRefinement_aux_compactEq (S T : SignedTree) :
    (nTree p S).compactEncoding n (nTree p T) = S.compactEncoding n T := by
  let idx := fun old cur : List ℕ ↦ (old ++ cur.filter (fun j ↦ j ∉ old)).idxOf
  let key := fun (X Y : SignedTree) (a : ℕ) ↦
    if a < n then a else n + idx (X.links.flatMap Link.keys) (Y.links.flatMap Link.keys) a
  have keyEq (a) : key (nTree p S) (nTree p T) (p.keys a) = key S T a := by
    unfold key idx
    rw [starRefinement_aux_keyIds,starRefinement_aux_keyIds,starRefinement_aux_equivIndex]
    simp only [starRefinement_aux_realKey]
    split
    · exact p.fixed a ‹_›
    · rfl
  unfold SignedTree.compactEncoding
  dsimp only
  rw [starRefinement_aux_bagIds,starRefinement_aux_bagIds,starRefinement_aux_linkIds,
    starRefinement_aux_linkIds]
  congr 2
  · change (T.bags.map (nBag p)).map _ = _
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    have e : key (nTree p S) (nTree p T) ∘ (nBag p b).label = key S T ∘ b.label :=
      funext fun i ↦ keyEq _
    unfold key idx at e
    simp only [Function.comp_apply,e]
    simp only [starRefinement_aux_nameBag,starRefinement_aux_equivIndex]
  · change (T.links.map (nLink p)).map _ = _
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    have e : (nLink p l).keys.map (key (nTree p S) (nTree p T)) = l.keys.map (key S T) := by
      rw [starRefinement_aux_nameLink,List.map_map]
      exact List.map_congr_left fun a _ ↦ keyEq a
    unfold key idx at e
    simp only [Function.comp_apply,e]
    simp only [starRefinement_aux_nameLink,starRefinement_aux_equivIndex]

end StarNames

section StarTransport

open Set
local notation "RtBag" => StarRefinement.Bag
local notation "RtLink" => StarRefinement.Link
local notation "RtTree" => StarRefinement.SumTree
local notation "nBag" => starRefinement_aux_nameBag
local notation "nLink" => starRefinement_aux_nameLink
local notation "nTree" => starRefinement_aux_nameTree
local notation "nInv" => starRefinement_aux_inv

variable {n : ℕ} (p : starRefinement_aux_names n) {O T U : RtTree} {b c : RtBag} {l : RtLink}

def starRefinement_aux_moveBag (b : RtBag) : RtBag :=
  {b with id := p.bags b.id, label := p.keys ∘ b.label}

def starRefinement_aux_moveLink (l : RtLink) : RtLink :=
  ⟨p.links l.id,p.bags l.left,p.bags l.right,l.keys.map p.keys⟩

def starRefinement_aux_moveTree (T : RtTree) : RtTree :=
  ⟨T.bags.map (starRefinement_aux_moveBag p), T.links.map (starRefinement_aux_moveLink p)⟩

local notation "rBag" => starRefinement_aux_moveBag
local notation "rLink" => starRefinement_aux_moveLink
local notation "rTree" => starRefinement_aux_moveTree

private theorem starRefinement_aux_unmoveBag (b : RtBag) : rBag (nInv p) (rBag p b) = b := by
  simp [starRefinement_aux_moveBag,starRefinement_aux_inv,Function.comp_def]

private theorem starRefinement_aux_unmoveLink (l : RtLink) : rLink (nInv p) (rLink p l) = l := by
  simp [starRefinement_aux_moveLink,starRefinement_aux_inv,Function.comp_def]

private theorem starRefinement_aux_moveBagInj : Function.Injective (rBag p) :=
  Function.LeftInverse.injective (g := rBag (nInv p)) (starRefinement_aux_unmoveBag p)

private theorem starRefinement_aux_moveLinkInj : Function.Injective (rLink p) :=
  Function.LeftInverse.injective (g := rLink (nInv p)) (starRefinement_aux_unmoveLink p)

private theorem starRefinement_aux_moveBagMem (b : RtBag) (T : RtTree) :
    rBag p b ∈ (rTree p T).bags ↔ b ∈ T.bags :=
  List.mem_map_of_injective (starRefinement_aux_moveBagInj p)

private theorem starRefinement_aux_moveLinkMem (l : RtLink) (T : RtTree) :
    rLink p l ∈ (rTree p T).links ↔ l ∈ T.links :=
  List.mem_map_of_injective (starRefinement_aux_moveLinkInj p)

private theorem starRefinement_aux_moveKeys (a : ℕ) (l : RtLink) :
    p.keys a ∈ (rLink p l).labels ↔ a ∈ l.labels := by
  simp [StarRefinement.Link.labels,starRefinement_aux_moveLink]

private theorem starRefinement_aux_moveLab (a : ℕ) (b : RtBag) :
    p.keys a ∈ (rBag p b).labels ↔ a ∈ b.labels := by
  simp [StarRefinement.Bag.labels,starRefinement_aux_moveBag,Function.comp_def]

private theorem starRefinement_aux_movePre (b : RtBag) (l : RtLink) :
    (rBag p b).label ⁻¹' (rLink p l).labels = b.label ⁻¹' l.labels :=
  Set.ext fun i ↦ starRefinement_aux_moveKeys p (b.label i) l

private theorem starRefinement_aux_moveInc (l : RtLink) (a : ℕ) :
    (rLink p l).incident (p.bags a) ↔ l.incident a := by
  simp [StarRefinement.Link.incident,starRefinement_aux_moveLink]

private theorem starRefinement_aux_moveLen (l : RtLink) :
    (rLink p l).keys.length = l.keys.length := List.length_map _

private theorem starRefinement_aux_moveMarked (T : RtTree) (b : RtBag) :
    (rTree p T).marked (rBag p b) ↔ T.marked b := by
  have cg : (rBag p b).isCographic = b.isCographic := by
    simp only [StarRefinement.Bag.isCographic,starRefinement_aux_moveBag]
    cases b.rep <;> rfl
  unfold StarRefinement.SumTree.marked
  rw [cg]
  change _ ∧ (∃ l ∈ T.links.map (rLink p), l.incident (p.bags b.id) ∧ _) ↔ _
  simp only [List.mem_map,exists_exists_and_eq_and,starRefinement_aux_moveInc,starRefinement_aux_moveLen]

private theorem starRefinement_aux_moveAllows {R : Type} [CommRing R] (b : RtBag) (x : ℕ → R) :
    (rBag p b).allows x ↔ b.allows (x ∘ p.keys) := by
  simp only [StarRefinement.Bag.allows,starRefinement_aux_moveBag,Function.comp_apply]
  cases b.rep <;> rfl

private theorem starRefinement_aux_moveRep (b : RtBag) (M : Matroid (Fin b.edges)) :
    (rBag p b).represents M ↔ b.represents M := by
  simp only [StarRefinement.Bag.represents,starRefinement_aux_moveBag]
  cases b.rep <;> rfl

private theorem starRefinement_aux_moveProperEnd (b : RtBag) (M : Matroid (Fin b.edges)) (l : RtLink) :
    StarRefinement.ProperEnd (rBag p b) M (rLink p l) ↔ StarRefinement.ProperEnd b M l := by
  simp only [StarRefinement.ProperEnd,starRefinement_aux_movePre,starRefinement_aux_moveLen]
  cases l.keys.length <;> rfl

private theorem starRefinement_aux_moveInitial (x : Bag) :
    starRefinement_aux_bag (nBag p x) = rBag p (starRefinement_aux_bag x) := by
  simp only [starRefinement_aux_bag,starRefinement_aux_nameBag,starRefinement_aux_moveBag]
  cases x.kind <;> rfl

theorem starRefinement_aux_moveSource (S : SignedTree) :
    starRefinement_aux_tree (nTree p S) = rTree p (starRefinement_aux_tree S) := by
  simp only [starRefinement_aux_tree,starRefinement_aux_nameTree,starRefinement_aux_moveTree,
    List.map_map,Function.comp_def,starRefinement_aux_moveInitial]
  rfl

private theorem starRefinement_aux_moveSign (S : SignedTree) (T : RtTree) (b : RtBag) :
    starRefinement_aux_neg (nTree p S) (rTree p T) (rBag p b) = starRefinement_aux_neg S T b := by
  funext i
  simp [starRefinement_aux_neg,starRefinement_aux_sign,starRefinement_aux_moveBag,
    starRefinement_aux_moveTree,starRefinement_aux_moveLink,starRefinement_aux_nameTree,
    starRefinement_aux_nameLink,starRefinement_aux_at,starRefinement_aux_nameBag,Function.comp_def]

private theorem starRefinement_aux_moveData {S : SignedTree} (hs : S.Labelled n) (b : RtBag) :
    starRefinement_aux_dataOf (nTree p S) (rBag p b) = starRefinement_aux_dataOf S b := by
  by_cases h : starRefinement_aux_keep S b
  · obtain ⟨a,ha,rfl⟩ := h
    have e := starRefinement_aux_data_init (starRefinement_aux_nameLabelled p hs)
      (b := nBag p a) (List.mem_map_of_mem ha)
    have hdata (u v : RtBag) (h : u = v) :
        HEq (starRefinement_aux_dataOf (nTree p S) u) (starRefinement_aux_dataOf (nTree p S) v) :=
      by subst v; rfl
    have eq := hdata _ _ (starRefinement_aux_moveInitial p a)
    have same := eq_of_heq eq
    exact same.symm.trans (e.trans (starRefinement_aux_data_init hs ha).symm)
  · have h' : ¬ starRefinement_aux_keep (nTree p S) (rBag p b) := by
      rintro ⟨x,hx,he⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [starRefinement_aux_moveInitial] at he
      exact h ⟨_,ha,starRefinement_aux_moveBagInj p he⟩
    unfold starRefinement_aux_dataOf
    rw [dite_eq_right h,dite_eq_right h']
    rfl

theorem starRefinement_aux_moveOut {S : SignedTree} (hs : S.Labelled n) (T : RtTree) :
    starRefinement_aux_out (nTree p S) (rTree p T) = nTree p (starRefinement_aux_out S T) := by
  unfold starRefinement_aux_out
  change SignedSumTrees.SignedTree.mk _ _ = SignedSumTrees.SignedTree.mk
    ((T.bags.map (starRefinement_aux_materialize S T)).map (nBag p))
    ((T.links.map starRefinement_aux_back).map (nLink p))
  congr 1
  · change (T.bags.map (rBag p)).map _ = _
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,starRefinement_aux_materialize,starRefinement_aux_moveSign]
    exact congrArg (fun d : starRefinement_aux_data b.edges ↦
      SignedSumTrees.Bag.mk (p.bags b.id) b.edges d.r d.A d.kind (p.keys ∘ b.label)
        (starRefinement_aux_neg S T b)) (starRefinement_aux_moveData p hs b)
  · simp only [starRefinement_aux_moveTree,List.map_map]
    rfl

private theorem starRefinement_aux_movePath {ls : List RtLink} {a b : ℕ} (h : StarRefinement.joined ls a b) :
    StarRefinement.joined (ls.map (rLink p)) (p.bags a) (p.bags b) := by
  induction h with
  | rel i j h =>
    obtain ⟨l,hl,rfl,rfl⟩ := h
    exact .rel _ _ ⟨_,List.mem_map_of_mem (f := rLink p) hl,rfl,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

private theorem starRefinement_aux_movePathIff (ls : List RtLink) (a b : ℕ) :
    StarRefinement.joined (ls.map (rLink p)) (p.bags a) (p.bags b) ↔ StarRefinement.joined ls a b := by
  refine ⟨fun h ↦ ?_,starRefinement_aux_movePath p⟩
  have j := starRefinement_aux_movePath (nInv p) h
  simp only [List.map_map,Function.comp_def,starRefinement_aux_unmoveLink] at j
  simpa [starRefinement_aux_inv] using j

private theorem starRefinement_aux_moveShortPath (ls : List RtLink) (j : RtLink) (a b : ℕ) :
    StarRefinement.joined ((ls.map (rLink p)).filter fun l ↦ l.id != (rLink p j).id)
      (p.bags a) (p.bags b) ↔ StarRefinement.joined (ls.filter fun l ↦ l.id != j.id) a b := by
  rw [List.filter_map]
  have he : (fun l ↦ (rLink p l).id != (rLink p j).id) = (fun l : RtLink ↦ l.id != j.id) := by
    funext l
    apply Bool.eq_iff_iff.mpr
    simp [starRefinement_aux_moveLink]
  simp only [Function.comp_def,he,starRefinement_aux_movePathIff]

private theorem starRefinement_aux_moveBagIds (S : RtTree) :
    (rTree p S).bags.map StarRefinement.Bag.id = (S.bags.map StarRefinement.Bag.id).map p.bags := by
  simp only [starRefinement_aux_moveTree,List.map_map]
  rfl

private theorem starRefinement_aux_moveLinkIds (S : RtTree) :
    (rTree p S).links.map StarRefinement.Link.id = (S.links.map StarRefinement.Link.id).map p.links := by
  simp only [starRefinement_aux_moveTree,List.map_map]
  rfl

private theorem starRefinement_aux_moveKeyIds (S : RtTree) :
    (rTree p S).links.flatMap StarRefinement.Link.keys = (S.links.flatMap StarRefinement.Link.keys).map p.keys := by
  simp only [starRefinement_aux_moveTree,List.flatMap_map,List.map_flatMap]
  rfl

private theorem starRefinement_aux_moveTopology (h : O.topology) : (rTree p O).topology := by
  obtain ⟨ne,bags,links,ends,path⟩ := h
  unfold StarRefinement.SumTree.topology
  dsimp only
  rw [starRefinement_aux_moveBagIds,starRefinement_aux_moveLinkIds]
  refine ⟨by simpa using ne, bags.map p.bags.injective,links.map p.links.injective,?_,?_⟩
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,b,c⟩ := ends l hl
    exact ⟨List.mem_map_of_mem a,List.mem_map_of_mem b,
      fun e ↦ c ((starRefinement_aux_moveShortPath p O.links l l.left l.right).mp e)⟩
  · intro v hv w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    exact starRefinement_aux_movePath p (path a ha b hb)

private theorem starRefinement_aux_moveRealMem (i : Fin n) (x : RtBag) :
    i.val ∈ (rBag p x).labels ↔ i.val ∈ x.labels := by
  simpa only [p.fixed i i.isLt] using starRefinement_aux_moveLab p i x

private theorem starRefinement_aux_moveLabelling (h : O.labelling n) : (rTree p O).labelling n := by
  obtain ⟨slots,real,keys,big,iff⟩ := h
  unfold StarRefinement.SumTree.labelling
  rw [starRefinement_aux_moveKeyIds]
  refine ⟨?_,?_,keys.map p.keys.injective,?_,?_⟩
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hi,hs⟩ := slots b hb
    exact ⟨p.keys.injective.comp hi,fun i h ↦ hs i ((starRefinement_aux_realKey p _).mp h)⟩
  · intro i
    obtain ⟨b,⟨hb,hm⟩,hu⟩ := real i
    refine ⟨rBag p b,⟨List.mem_map_of_mem hb,(starRefinement_aux_moveRealMem p i b).mpr hm⟩,?_⟩
    rintro v ⟨hv,hi⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact congrArg (rBag p) (hu c ⟨hc,(starRefinement_aux_moveRealMem p i c).mp hi⟩)
  · intro j hj v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show v ∈ l.keys.map p.keys from hv)
    exact le_of_not_gt fun h ↦ (not_lt.mpr (big l hl a ha)) ((starRefinement_aux_realKey p _).mp h)
  · intro v hv z ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,rfl⟩ := p.keys.surjective z
    have hn : n ≤ a := le_of_not_gt fun h ↦ not_lt.mpr ha ((starRefinement_aux_realKey p _).mpr h)
    rw [starRefinement_aux_moveLab,iff b hb a hn]
    change _ ↔ ∃ j ∈ O.links.map (rLink p), j.incident (p.bags b.id) ∧ p.keys a ∈ j.labels
    simp only [List.mem_map,exists_exists_and_eq_and,starRefinement_aux_moveInc,
      starRefinement_aux_moveKeys]
    rfl

open StarRefinement
open private EndWitness TriAt
  IsOld StrongMiddle
  HubId Common
  Common.mk from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_moveEnds (h : EndWitness T b) :
    EndWitness (rTree p T) (rBag p b) := by
  obtain ⟨M,hr,he⟩ := h
  refine ⟨M,(starRefinement_aux_moveRep p _ _).mpr hr,?_⟩
  intro j hj hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  exact (starRefinement_aux_moveProperEnd p _ _ _).mpr
    (he l hl ((starRefinement_aux_moveInc p l b.id).mp hi))

private theorem starRefinement_aux_moveLine (h : SameLine b c l) :
    SameLine (rBag p b) (rBag p c) (rLink p l) := by
  intro x hx
  rw [starRefinement_aux_moveAllows,starRefinement_aux_moveAllows]
  exact h _ fun a ha ↦ hx _ (mt (starRefinement_aux_moveKeys p a l).mp ha)

theorem starRefinement_aux_moveProper (h : T.proper n) :
    (rTree p T).proper n := by
  refine ⟨starRefinement_aux_moveTopology p h.1,starRefinement_aux_moveLabelling p h.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact starRefinement_aux_moveEnds p (h.2.2.1 b hb)
  · intro j hj ha x hx hi y hy hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    rw [starRefinement_aux_moveLen] at ha
    exact starRefinement_aux_moveLine p
      (h.2.2.2 l hl ha b hb (p.bags.injective hi) c hc (p.bags.injective hk))

theorem starRefinement_aux_moveStars (h : StarOutput O T) :
    StarOutput (rTree p O) (rTree p T) := by
  constructor
  · intro x hx hn
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact (starRefinement_aux_moveBagMem p b T).mpr
      (h.1 b hb (mt (starRefinement_aux_moveMarked p O b).mpr hn))
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  have g := h.2 b hb
  have eq : (rBag p b).rep = b.rep := rfl
  rw [eq]
  cases hr : b.rep with
  | matrix =>
    rw [hr] at g
    exact (starRefinement_aux_moveBagMem p b O).mpr g
  | graphic v G =>
    rw [hr] at g
    intro hn
    obtain ⟨loop,hi⟩ := g (mt (starRefinement_aux_moveBagMem p b O).mpr hn)
    refine ⟨loop,?_⟩
    intro j hj ha ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    rw [starRefinement_aux_moveLen] at ht
    rw [starRefinement_aux_movePre]
    exact hi l hl ((starRefinement_aux_moveInc p l b.id).mp ha) ht
  | cographic v G =>
    rw [hr] at g
    intro j hj ha ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    rw [starRefinement_aux_moveLen] at ht
    rw [starRefinement_aux_movePre]
    exact g l hl ((starRefinement_aux_moveInc p l b.id).mp ha) ht

private def starRefinement_aux_moveTri (l : TriAt T b) : TriAt (rTree p T) (rBag p b) :=
  ⟨rLink p l.val,(starRefinement_aux_moveLinkMem p _ _).mpr l.property.1,
    (starRefinement_aux_moveInc p l.val b.id).mpr l.property.2.1,
    (starRefinement_aux_moveLen p _).trans l.property.2.2⟩

private theorem starRefinement_aux_moveTriOnto :
    Function.Surjective (starRefinement_aux_moveTri (T := T) (b := b) p) := by
  rintro ⟨j,hj,hi,ht⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  rw [starRefinement_aux_moveLen] at ht
  exact ⟨⟨l,hl,(starRefinement_aux_moveInc p l b.id).mp hi,ht⟩,rfl⟩

private def starRefinement_aux_triEquiv : TriAt T b ≃ TriAt (rTree p T) (rBag p b) :=
  Equiv.ofBijective (starRefinement_aux_moveTri p)
    ⟨fun _ _ he ↦ Subtype.ext (starRefinement_aux_moveLinkInj p (congrArg Subtype.val he)),
      starRefinement_aux_moveTriOnto p⟩

private theorem starRefinement_aux_moveOld (O : RtTree) (l : RtLink) :
    IsOld (rTree p O) (rLink p l) ↔ IsOld O l := by
  unfold IsOld
  rw [starRefinement_aux_moveLinkIds]
  exact List.mem_map_of_injective p.links.injective

private theorem starRefinement_aux_moveHub {i : ℕ} (h : HubId O i) :
    HubId (rTree p O) (p.bags i) := by
  intro x hx hn
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact p.bags.injective.ne (h b hb (mt (starRefinement_aux_moveMarked p O b).mpr hn))

private theorem starRefinement_aux_moveMiddle (h : StrongMiddle T b) :
    StrongMiddle (rTree p T) (rBag p b) := by
  obtain ⟨v,G,hr,hs,hg,hc,hi,ht⟩ := h
  refine ⟨v,G,hr,hs,hg,hc,hi,?_⟩
  intro j
  obtain ⟨l,rfl⟩ := starRefinement_aux_moveTriOnto p j
  simp only [starRefinement_aux_moveTri,starRefinement_aux_movePre]
  exact ht l

private theorem starRefinement_aux_moveCommon (h : Common n O T) :
    Common n (rTree p O) (rTree p T) := by
  obtain ⟨topo,lab,arity,lines,ids,fixed,hubs⟩ := h
  refine Common.mk (starRefinement_aux_moveTopology p topo) (starRefinement_aux_moveLabelling p lab) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    rw [starRefinement_aux_moveLen]
    exact arity l hl
  · intro j hj ha x hx hi y hy hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    rw [starRefinement_aux_moveLen] at ha
    exact starRefinement_aux_moveLine p (lines l hl ha b hb
      ((starRefinement_aux_moveInc p l b.id).mp hi) c hc ((starRefinement_aux_moveInc p l c.id).mp hk))
  · rw [starRefinement_aux_moveLinkIds,starRefinement_aux_moveLinkIds]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (ids _ hj)
  · intro x hx hn
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem,neg⟩ := fixed b hb (mt (starRefinement_aux_moveMarked p O b).mpr hn)
    exact ⟨List.mem_map_of_mem mem,mt (starRefinement_aux_moveMarked p T b).mp neg⟩
  · intro j hj hf
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨c,hc,hi,hm,hb⟩ := hubs l hl (mt (starRefinement_aux_moveOld p O l).mpr hf)
    exact ⟨rBag p c,List.mem_map_of_mem hc,(starRefinement_aux_moveInc p _ _).mpr hi,
      starRefinement_aux_moveMiddle p hm,starRefinement_aux_moveHub p hb⟩

open private Frame Frame.mk Frame.core Frame.models Frame.graph Frame.cuts Frame.reserved Frame.singles
  ActiveBag ActiveBag.mk FinalDisplay FinalDisplay.mk FinalDisplay.graph FinalDisplay.sign
  GroupOptimization.StarRefinement.redraw redrawTree mapBags normalized_display_at
  from GroupOptimization.TU.StarRefinement

private abbrev starRefinement_aux_moveCore (K : StarRefinement.Core b) :
    StarRefinement.Core (rBag p b) := ⟨K.verts,K.edges,K.graph,K.cls,K.neg⟩

private theorem starRefinement_aux_moveModel {K : StarRefinement.Core b} (h : K.models) :
    (starRefinement_aux_moveCore p K).models := by
  obtain ⟨cg,size,simple,conn,all,⟨M,rep,cls,eq⟩,allows⟩ := h
  refine ⟨?_,size,simple,conn,all,⟨M,(starRefinement_aux_moveRep p _ _).mpr rep,cls,eq⟩,?_⟩
  · simp only [StarRefinement.Bag.isCographic,starRefinement_aux_moveBag] at cg ⊢
    cases hrep : b.rep <;> rw [hrep] at cg <;> exact cg
  · intro x
    exact (starRefinement_aux_moveAllows p b x).trans (allows _)

private theorem starRefinement_aux_moveProjection (K : StarRefinement.Core b) (l : RtLink) :
    (starRefinement_aux_moveCore p K).projection (rLink p l).labels = K.projection l.labels := by
  ext j
  exact exists_congr (fun i ↦ and_congr (starRefinement_aux_moveKeys p (b.label i) l) Iff.rfl)

private def starRefinement_aux_moveFrame (F : Frame O T b) :
    Frame (rTree p O) (rTree p T) (rBag p b) := by
  let K := Frame.core F
  refine Frame.mk (starRefinement_aux_moveCore p K) (starRefinement_aux_moveModel p (Frame.models F))
    (by obtain ⟨v,G,h,c⟩ := Frame.graph F; exact ⟨v,G,h,c⟩) ?_ ?_ ?_
  · intro j
    obtain ⟨l,rfl⟩ := starRefinement_aux_moveTriOnto p j
    simp only [starRefinement_aux_moveTri,starRefinement_aux_moveProjection]
    exact Frame.cuts F l
  · intro j hf
    obtain ⟨l,rfl⟩ := starRefinement_aux_moveTriOnto p j
    have ht : ¬ IsOld O l.val := mt (starRefinement_aux_moveOld p O l.val).mpr hf
    obtain ⟨hx,hu⟩ := Frame.reserved F l ht
    refine ⟨?_,?_⟩
    · simp only [starRefinement_aux_moveTri,starRefinement_aux_moveProjection]
      exact hx
    intro i hi
    obtain ⟨k,rfl⟩ := starRefinement_aux_moveTriOnto p i
    simp only [starRefinement_aux_moveTri,starRefinement_aux_moveProjection] at hi
    rw [hu k hi]
  · intro j hj hi ha i hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    rw [starRefinement_aux_moveLen] at ha
    exact Frame.singles F l hl ((starRefinement_aux_moveInc p l b.id).mp hi) ha i
      ((starRefinement_aux_moveKeys p (b.label i) l).mp hm)

private theorem starRefinement_aux_moveActive (h : Nonempty (ActiveBag O T b)) :
    Nonempty (ActiveBag (rTree p O) (rTree p T) (rBag p b)) := by
  obtain ⟨⟨F,hm,hs⟩⟩ := h
  refine ⟨ActiveBag.mk (starRefinement_aux_moveFrame p F) ((starRefinement_aux_moveMarked p _ _).mpr hm) ?_⟩
  intro he
  obtain ⟨l,hl⟩ := hs he
  exact ⟨starRefinement_aux_moveTri p l,mt (starRefinement_aux_moveOld p _ _).mp hl⟩

private theorem starRefinement_aux_moveDisplay (D : FinalDisplay (T := T) b) :
    ∃ E : FinalDisplay (T := rTree p T) (rBag p b),
      GroupOptimization.StarRefinement.redraw (rBag p b) (FinalDisplay.graph E) (FinalDisplay.sign E) =
        rBag p (GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)) := by
  obtain ⟨v,G,s,hc,hg,hs,ht,he,hp,hz,hb⟩ := D
  refine ⟨FinalDisplay.mk v G s hc hg hs ?_ ?_ ?_ ?_ ?_,rfl⟩
  · intro j
    obtain ⟨l,rfl⟩ := starRefinement_aux_moveTriOnto p j
    simp only [starRefinement_aux_moveTri,starRefinement_aux_movePre]
    exact ht l
  · intro h
    exact starRefinement_aux_moveEnds p (he h)
  · intro i hi
    exact hp i fun l h ↦ hi (starRefinement_aux_moveTri p l)
      ((starRefinement_aux_moveKeys p (b.label i) l.val).mpr h)
  · intro x
    exact (starRefinement_aux_moveAllows p b x).trans
      ((hz _).trans (starRefinement_aux_moveAllows p _ x).symm)
  · intro x
    exact (starRefinement_aux_moveAllows p b x).trans
      ((hb _).trans (starRefinement_aux_moveAllows p _ x).symm)

private theorem starRefinement_aux_moveRedraw (T : RtTree) (b c : RtBag) :
    rTree p (redrawTree T b c) = redrawTree (rTree p T) (rBag p b) (rBag p c) := by
  simp only [starRefinement_aux_moveTree,redrawTree,mapBags,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : a = b
  · simp [h]
  · simp [h,(starRefinement_aux_moveBagInj p).ne h]

open private Matching Matching.mk Matching.tetra Matching.layer Matching.zSign Matching.out
  Tetrahedron.rim applyLayer applyLayer_on applyLayer_off Adjacent Adjacent.mk
  Fusion Fusion.mk Fusion.tree Fusion.out Fusion.matched Fusion.eps
  GroupOptimization.StarRefinement.moveLink GroupOptimization.StarRefinement.moveEnd fuse
  from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_redirect (l : RtLink) (i j : ℕ) :
    rLink p (GroupOptimization.StarRefinement.moveLink i j l) =
      GroupOptimization.StarRefinement.moveLink (p.bags i) (p.bags j) (rLink p l) := by
  simp [starRefinement_aux_moveLink,GroupOptimization.StarRefinement.moveLink,GroupOptimization.StarRefinement.moveEnd,apply_ite]

private theorem starRefinement_aux_moveFuse (T : RtTree) (b m g : RtBag) (l : RtLink) :
    rTree p (fuse T b m g l) = fuse (rTree p T) (rBag p b) (rBag p m) (rBag p g) (rLink p l) := by
  simp only [fuse,starRefinement_aux_moveTree,List.map_cons,
    List.map_erase (starRefinement_aux_moveBagInj p),
    ← List.map_erase (starRefinement_aux_moveLinkInj p),List.map_map,Function.comp_def,
    starRefinement_aux_redirect]
  rfl

variable {v w : ℕ} {m : RtBag} {G : Polyhedra.Digraph v m.edges} {H : Polyhedra.Digraph w b.edges}

private def starRefinement_aux_moveMatch (D : Matching b m l H G) :
    Matching (rBag p b) (rBag p m) (rLink p l) H G := by
  obtain ⟨tet,nodes,layer,t,h,old,star,matched⟩ := D
  exact Matching.mk tet nodes layer t h
    (old.trans (starRefinement_aux_movePre p m l).symm)
    (star.trans (starRefinement_aux_movePre p b l).symm)
    (fun j ↦ congrArg p.keys (matched j))

private theorem starRefinement_aux_moveMatchOut (D : Matching b m l H G) (eps : Bool) :
    Matching.out (starRefinement_aux_moveMatch p D) eps = rBag p (Matching.out D eps) := by
  let a := Matching.layer D
  let f := fun j ↦ b.label ((Tetrahedron.rim (Matching.tetra D)) j)
  have e : applyLayer a (p.keys ∘ f) (p.keys ∘ m.label) = p.keys ∘ applyLayer a f m.label := by
    funext i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := hi
      simp only [Function.comp_apply,applyLayer_on]
    · simp only [Function.comp_apply,applyLayer_off _ _ _ hi]
  unfold Matching.out starRefinement_aux_moveBag
  congr 1

private theorem starRefinement_aux_moveFusion (F : Fusion n O T) :
    ∃ E : Fusion n (rTree p O) (rTree p T), Fusion.tree E = rTree p (Fusion.tree F) := by
  obtain ⟨b,m,l,⟨hb,hm,hl,ends⟩,fresh,ar,hub,only,bare,w,v,H,G,hb',hm',sz,loop,rob,tri,D,eps,eq⟩ := F
  have adj : Adjacent (rTree p T) (rBag p b) (rBag p m) (rLink p l) :=
    Adjacent.mk (List.mem_map_of_mem hb) (List.mem_map_of_mem hm) (List.mem_map_of_mem hl)
      (by simpa [starRefinement_aux_moveBag,starRefinement_aux_moveLink,StarRefinement.sameEnds]
        using ends)
  have k4 : StarRefinement.BareK4 (rBag p b) (rLink p l) := by
    obtain ⟨w,K,he,hw,hs,hg,hk⟩ := bare
    exact ⟨w,K,he,hw,hs,hg,(starRefinement_aux_movePre p b l).symm ▸ hk⟩
  refine ⟨Fusion.mk (rBag p b) (rBag p m) (rLink p l) adj
    (mt (starRefinement_aux_moveOld p O l).mp fresh) ((starRefinement_aux_moveLen p l).trans ar)
    (starRefinement_aux_moveHub p hub) ?_ k4 w v H G hb' hm' sz loop rob ?_
    (starRefinement_aux_moveMatch p D) eps ?_,?_⟩
  · intro j
    obtain ⟨t,rfl⟩ := starRefinement_aux_moveTriOnto p j
    exact congrArg (rLink p) (only t)
  · intro j
    obtain ⟨t,rfl⟩ := starRefinement_aux_moveTriOnto p j
    simp only [starRefinement_aux_moveTri,starRefinement_aux_movePre]
    exact tri t
  · exact eq
  · change fuse (rTree p T) (rBag p b) (rBag p m)
      (Matching.out (starRefinement_aux_moveMatch p D) eps) (rLink p l) =
      rTree p (fuse T b m (Matching.out D eps) l)
    rw [starRefinement_aux_moveMatchOut,starRefinement_aux_moveFuse]

open private Slot Slot.mk Slot.key Slot.cls Slot.neg slotsOf slotValues fitsSlots
  Routing Routing.mk Routing.list Routing.middle Routing.left Routing.right Part Part.left Part.middle Part.right
  Rerouting Rerouting.mk Rerouting.route Rerouting.assign Rerouting.keyPart Rerouting.attachPart
  Realizes Realizes.mk Realizes.bag armSlots lowerSlot freshSlots CapData
  from GroupOptimization.TU.StarRefinement

variable {e : ℕ}

private def starRefinement_aux_moveSlot (a : Slot e) : Slot e :=
  Slot.mk (p.keys (Slot.key a)) (Slot.cls a) (Slot.neg a)

local notation "rSlot" => starRefinement_aux_moveSlot

private theorem starRefinement_aux_slotInv (a : Slot e) : rSlot (nInv p) (rSlot p a) = a := by
  obtain ⟨z,i,s⟩ := a
  simp [starRefinement_aux_moveSlot,starRefinement_aux_inv]

private theorem starRefinement_aux_slotInj : Function.Injective (rSlot (e := e) p) :=
  Function.LeftInverse.injective (g := rSlot (nInv p)) (starRefinement_aux_slotInv p)

private theorem starRefinement_aux_slotOnto : Function.Surjective (rSlot (e := e) p) := by
  intro a
  refine ⟨rSlot (nInv p) a,?_⟩
  obtain ⟨z,i,s⟩ := a
  simp [starRefinement_aux_moveSlot,starRefinement_aux_inv]

private theorem starRefinement_aux_moveSlots (K : StarRefinement.Core b) :
    slotsOf (starRefinement_aux_moveCore p K) = (slotsOf K).map (rSlot p) := by
  rw [slotsOf,slotsOf,List.map_ofFn]
  rfl

private theorem starRefinement_aux_moveFits {R : Type} [CommRing R] (G : Polyhedra.Digraph v e)
    (xs : List (Slot e)) (x : ℕ → R) :
    fitsSlots G (xs.map (rSlot p)) x ↔ fitsSlots G xs (x ∘ p.keys) := by
  have h : slotValues (xs.map (rSlot p)) x = slotValues xs (x ∘ p.keys) := by
    funext j
    rw [slotValues,slotValues,List.map_map]
    rfl
  unfold fitsSlots
  rw [h]

private theorem starRefinement_aux_moveRealizes {G : Polyhedra.Digraph v e} {xs ys : List (Slot e)}
    {i j : ℕ} (h : ys = xs.map (rSlot p)) (hi : j = p.bags i)
    (X : Realizes G xs i) : ∃ Y : Realizes G ys j, Realizes.bag Y = rBag p (Realizes.bag X) := by
  subst ys j
  obtain ⟨b,K,hK,hb,order,labels,sign,hv,he,vertex,edge,tails,heads,cls,model,display⟩ := X
  let order' := order.trans (finCongr (List.length_map (rSlot p) (as := xs)).symm)
  have get (i : Fin b.edges) : (xs.map (rSlot p))[order' i] = rSlot p xs[order i] := by
    change (xs.map (rSlot p))[(order i).val]'(by simpa only [List.length_map] using (show (order i).val < xs.length from (order i).isLt)) = rSlot p xs[(order i).val]
    rw [List.getElem_map]
  refine ⟨Realizes.mk (rBag p b) (starRefinement_aux_moveCore p K)
    (starRefinement_aux_moveModel p hK) (congrArg p.bags hb) order' ?_ sign hv he vertex edge
    tails heads ?_ ?_ ?_,rfl⟩
  · intro i
    exact (congrArg p.keys (labels i)).trans (congrArg Slot.key (get i)).symm
  · intro i
    exact (cls i).trans (congrArg Slot.cls (get i)).symm
  · intro R inst x
    exact (starRefinement_aux_moveAllows p _ x).trans
      ((model R _).trans (starRefinement_aux_moveFits p G xs x).symm)
  · obtain ⟨w,H,e,c,s,t⟩ := display
    exact ⟨w,H,e,c,s,fun h ↦ t (by simpa using h)⟩

private theorem starRefinement_aux_moveRouting {K : StarRefinement.Core b}
    {A : Set (Fin K.verts)} (F : Rerouting (T := T) K A) :
    ∃ D : Rerouting (T := rTree p T) (starRefinement_aux_moveCore p K) A,
      (∀ j, Routing.list (Rerouting.route D) j =
        (Routing.list (Rerouting.route F) j).map (rSlot p)) ∧
      ∀ a, Rerouting.assign D (rSlot p a) = Rerouting.assign F a := by
  obtain ⟨⟨l,m,r,allL,keepL,keepR,inside⟩,asgn,tag,spec,mid,whole,left,center,right,middle,single⟩ := F
  let R : Routing K.graph A (slotsOf (starRefinement_aux_moveCore p K)) :=
    Routing.mk (l.map (rSlot p)) (m.map (rSlot p)) (r.map (rSlot p))
      (by rw [starRefinement_aux_moveSlots]; simpa only [List.map_append] using allL.map (rSlot p))
      (by
        intro a ha
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
        exact keepL s hs)
      (by
        intro a ha
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
        exact keepR s hs)
      (by
        intro a ha
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
        exact inside s hs)
  let K' := starRefinement_aux_moveCore p K
  let e := starRefinement_aux_triEquiv p (T := T) (b := b)
  let a' := asgn ∘ rSlot (nInv p)
  let tag' := tag ∘ e.symm
  have key (a) : a' (rSlot p a) = asgn a := by simp [a',starRefinement_aux_slotInv]
  have tr (j) : tag' (starRefinement_aux_moveTri p j) = tag j :=
    congrArg tag (e.symm_apply_apply j)
  have slots (a) : rSlot p a ∈ slotsOf K' ↔ a ∈ slotsOf K := by
    rw [starRefinement_aux_moveSlots]
    exact List.mem_map_of_injective (starRefinement_aux_slotInj p)
  have part (xs : List (Slot K.edges)) (d : Part)
      (h : ∀ a, a ∈ xs ↔ a ∈ slotsOf K ∧ asgn a = d) (a : Slot K.edges) :
      a ∈ xs.map (rSlot p) ↔ a ∈ slotsOf K' ∧ a' a = d := by
    obtain ⟨z,rfl⟩ := starRefinement_aux_slotOnto p a
    rw [List.mem_map_of_injective (starRefinement_aux_slotInj p)]
    exact (h z).trans (and_congr (slots z).symm (by rw [key]))
  refine ⟨Rerouting.mk R a' tag' ?_ ?_ ?_ (part l _ left) (part m _ center) (part r _ right)
    ?_ ?_,fun j ↦ ?_,key⟩
  · intro i
    obtain ⟨j,rfl⟩ := starRefinement_aux_moveTriOnto p i
    rw [tr]
    simp only [starRefinement_aux_moveTri,starRefinement_aux_moveProjection]
    exact spec j
  · intro i
    obtain ⟨j,rfl⟩ := starRefinement_aux_moveTriOnto p i
    rw [tr]
    simp only [starRefinement_aux_moveTri,starRefinement_aux_moveProjection]
    exact mid j
  · intro i s hs
    obtain ⟨j,rfl⟩ := starRefinement_aux_moveTriOnto p i
    obtain ⟨z,rfl⟩ := starRefinement_aux_slotOnto p s
    exact (key z).trans ((whole j z ((starRefinement_aux_moveKeys p (Slot.key z) j.val).mp hs)).trans (tr j).symm)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show z ∈ m.map (rSlot p) from hz)
    obtain ⟨j,hj,ht⟩ := middle a ha
    exact ⟨starRefinement_aux_moveTri p j,(starRefinement_aux_moveKeys p _ _).mpr hj,(tr j).trans ht⟩
  · intro u hu
    change l.map (rSlot p) = []
    have h : l = [] := single u hu
    rw [h,List.map_nil]
  · cases j <;> rfl

private theorem starRefinement_aux_moveAttach {K : StarRefinement.Core b}
    {A : Set (Fin K.verts)} {F : Rerouting (T := T) K A}
    {D : Rerouting (T := rTree p T) (starRefinement_aux_moveCore p K) A}
    (h : ∀ a, Rerouting.assign D (rSlot p a) = Rerouting.assign F a)
    (hi : Function.Injective b.label) (l : RtLink) :
    Rerouting.attachPart D (rLink p l) = Rerouting.attachPart F l := by
  have aux (z : ℕ) : Rerouting.keyPart D (p.keys z) = Rerouting.keyPart F z := by
    unfold Rerouting.keyPart
    by_cases hz : z ∈ b.labels
    · have he := (starRefinement_aux_moveLab p z b).mpr hz
      have eq : he.choose = hz.choose :=
        hi (p.keys.injective (he.choose_spec.trans (congrArg p.keys hz.choose_spec.symm)))
      rw [dite_eq_left he,dite_eq_left hz,eq]
      exact h (Slot.mk z (K.cls hz.choose) (K.neg hz.choose))
    · rw [dite_eq_right (mt (starRefinement_aux_moveLab p z b).mp hz),dite_eq_right hz]
  unfold Rerouting.attachPart
  simp only [starRefinement_aux_moveLink]
  cases l.keys with
  | nil => rfl
  | cons z t => exact aux z

open private nextBag nextLink nextKey newBagId nextBlock block_fresh blockIndex bagRecord
  Layer Layer.mk Layer.link Layer.key makeLayer sideNum sideList sideLayers addedLayers
  BundleSlot BundleSlot.mk BundleSlot.key BundleSlot.lane BundleSlot.neg bundleBag bundleOld
  bundleFresh bundleRec rawMid GroupOptimization.StarRefinement.active bundleGraph from GroupOptimization.TU.StarRefinement

/-- During a split the two new bag names, two new link names and six new keys
are taken from unused blocks in their respective name spaces. -/
private def starRefinement_aux_blocksAgree (T : RtTree) : Prop :=
  (∀ i, i < 6 → p.bags (nextBag T + i) = nextBag (rTree p T) + i) ∧
  (∀ i, i < 6 → p.links (nextLink T + i) = nextLink (rTree p T) + i) ∧
  ∀ i, i < 6 → p.keys (nextKey T n + i) = nextKey (rTree p T) n + i

private theorem starRefinement_aux_moveNew (h : starRefinement_aux_blocksAgree p T)
    (b : RtBag) (d : Part) :
    newBagId (rTree p T) (rBag p b) d = p.bags (newBagId T b d) := by
  cases d
  · exact (h.1 0 (by decide)).symm
  · rfl
  · exact (h.1 1 (by decide)).symm

private theorem starRefinement_aux_moveNewKey (h : starRefinement_aux_blocksAgree p T)
    (b : RtBag) (d : Part) :
    Layer.key (makeLayer (rTree p T) n (rBag p b) d) = p.keys ∘ Layer.key (makeLayer T n b d) := by
  funext i
  simp only [makeLayer,Function.comp_apply,Nat.add_assoc]
  exact (h.2.2 _ (by cases d <;> simp only [sideNum] <;> omega)).symm

private theorem starRefinement_aux_moveLayer (h : starRefinement_aux_blocksAgree p T)
    (b : RtBag) (d : Part) :
    Layer.link (makeLayer (rTree p T) n (rBag p b) d) = rLink p (Layer.link (makeLayer T n b d)) := by
  have hk := starRefinement_aux_moveNewKey p h b d
  simp only [makeLayer] at hk
  simp only [makeLayer,starRefinement_aux_moveLink,List.map_ofFn,starRefinement_aux_moveNew p h,
    h.2.1 (sideNum d) (by cases d <;> decide),hk]
  rfl

private theorem starRefinement_aux_moveAdded (h : starRefinement_aux_blocksAgree p T)
    (b : RtBag) (two : Bool) :
    addedLayers (rTree p T) n (rBag p b) two = (addedLayers T n b two).map (rLink p) := by
  simp only [addedLayers,sideLayers,List.map_map,Function.comp_def,starRefinement_aux_moveLayer p h]

private theorem starRefinement_aux_moveArm {K : StarRefinement.Core b}
    {A : Set (Fin K.verts)} {F : Rerouting (T := T) K A}
    {D : Rerouting (T := rTree p T) (starRefinement_aux_moveCore p K) A}
    (h : starRefinement_aux_blocksAgree p T)
    (hl : ∀ d, Routing.list (Rerouting.route D) d = (Routing.list (Rerouting.route F) d).map (rSlot p))
    (idx : Fin 3 ≃ StarRefinement.cut K.graph A) (d : Part) :
    armSlots n D idx d = (armSlots n F idx d).map (rSlot p) := by
  unfold armSlots
  rw [hl,starRefinement_aux_moveNewKey p h]
  simp only [freshSlots,List.map_append,List.map_map,List.map_ofFn]
  rfl

private def starRefinement_aux_moveBundle (x : BundleSlot) : BundleSlot :=
  BundleSlot.mk (p.keys (BundleSlot.key x)) (BundleSlot.lane x) (BundleSlot.neg x)

private theorem starRefinement_aux_moveBundleBag (l : List BundleSlot) (id : ℕ) :
    bundleBag (p.bags id) (l.map (starRefinement_aux_moveBundle p)) = rBag p (bundleBag id l) := by
  let build := fun (m : ℕ) (f : Fin m → BundleSlot) (d : ℕ) ↦
    StarRefinement.Bag.mk d m (.graphic 3 (bundleGraph (fun i ↦ BundleSlot.lane (f i))))
      (fun i ↦ BundleSlot.key (f i)) (fun i ↦ BundleSlot.neg (f i))
  have aux (m k : ℕ) (f : Fin m → BundleSlot) (g : Fin k → BundleSlot) (e : m = k)
      (hh : ∀ i j, i.val = j.val → f i = starRefinement_aux_moveBundle p (g j)) :
      build m f (p.bags id) = rBag p (build k g id) := by
    subst k
    rw [show f = starRefinement_aux_moveBundle p ∘ g from funext fun i ↦ hh i i rfl]
    rfl
  exact aux _ _ (l.map (starRefinement_aux_moveBundle p)).get l.get (List.length_map _)
    (by intro i j he; simp [he])

private theorem starRefinement_aux_moveBundleOld (G : Polyhedra.Digraph v e)
    (A : Set (Fin v)) (idx : Fin 3 ≃ StarRefinement.cut G A) (x : Slot e) :
    bundleOld G A idx (rSlot p x) = starRefinement_aux_moveBundle p (bundleOld G A idx x) := by
  unfold bundleOld
  simp only [starRefinement_aux_moveSlot]
  rw [apply_dite (starRefinement_aux_moveBundle p)]
  rfl

private theorem starRefinement_aux_moveMid {K : StarRefinement.Core b}
    {A : Set (Fin K.verts)} {F : Rerouting (T := T) K A}
    {D : Rerouting (T := rTree p T) (starRefinement_aux_moveCore p K) A}
    (h : starRefinement_aux_blocksAgree p T)
    (hl : ∀ d, Routing.list (Rerouting.route D) d = (Routing.list (Rerouting.route F) d).map (rSlot p))
    (idx : Fin 3 ≃ StarRefinement.cut K.graph A) (two : Bool) :
    rawMid n two D idx = rBag p (rawMid n two F idx) := by
  have eq : Routing.middle (Rerouting.route D) = (Routing.middle (Rerouting.route F)).map (rSlot p) :=
    hl Part.middle
  unfold rawMid
  rw [← starRefinement_aux_moveBundleBag,eq]
  simp only [bundleRec,List.map_append,List.map_map,Function.comp_def,
    starRefinement_aux_moveBundleOld,sideLayers,List.flatMap_map,List.map_flatMap,
    starRefinement_aux_moveNewKey p h,bundleFresh,List.map_ofFn]
  rfl

open private chosenLinks Site Site.mk Site.tree Site.two Site.piece Site.shift
  Site.bags Site.links Site.route Site.drawing Site.frame Site.strong_middle Site.caps Site.index
  Site.member Site.labels Site.decreases Site.split Site.charged
  drawAll Drawn.bag drawAll_side drawAll_middle Common.arity Common.topology Common.labelling
  from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_moveChosen {K : StarRefinement.Core b}
    {A : Set (Fin K.verts)} (h : l ∈ chosenLinks (T := T) K A) :
    rLink p l ∈ chosenLinks (T := rTree p T) (starRefinement_aux_moveCore p K) A := by
  exact ⟨List.mem_map_of_mem h.1,(starRefinement_aux_moveInc p l b.id).mpr h.2.1,
    (starRefinement_aux_moveLen p _).trans h.2.2.1,
    (starRefinement_aux_moveProjection p _ _).trans h.2.2.2⟩

private theorem starRefinement_aux_siteTree (S : Site n O T b) :
    Site.tree S = StarRefinement.SumTree.mk
      (((GroupOptimization.StarRefinement.active (Site.two S)).map (Site.piece S)) ++ T.bags.erase b)
      (addedLayers T n b (Site.two S) ++ T.links.map (Site.shift S)) := rfl

private theorem starRefinement_aux_moveSiteTree (S : Site n O T b)
    (D : Site n (rTree p O) (rTree p T) (rBag p b))
    (h : starRefinement_aux_blocksAgree p T)
    (he : Site.two D = Site.two S)
    (hp : ∀ j ∈ GroupOptimization.StarRefinement.active (Site.two S), Site.piece D j = rBag p (Site.piece S j))
    (hs : ∀ l, Site.shift D (rLink p l) = rLink p (Site.shift S l)) :
    Site.tree D = rTree p (Site.tree S) := by
  rw [starRefinement_aux_siteTree,starRefinement_aux_siteTree,he,
    starRefinement_aux_moveAdded p h]
  simp only [starRefinement_aux_moveTree,List.map_append,List.map_map,
    List.map_erase (starRefinement_aux_moveBagInj p),Function.comp_def]
  exact congrArg₂ StarRefinement.SumTree.mk
    (congrArg (· ++ (T.bags.map (rBag p)).erase (rBag p b)) (List.map_congr_left hp))
    (congrArg ((sideLayers T n b (Site.two S)).map (fun x ↦ rLink p (Layer.link x)) ++ ·)
      (List.map_congr_left (l := T.links) fun x _ ↦ hs x))

set_option maxHeartbeats 1200000 in
private theorem starRefinement_aux_moveSite (C : Common n O T)
    (h : starRefinement_aux_blocksAgree p T) (S : Site n O T b) :
    ∃ D : Site n (rTree p O) (rTree p T) (rBag p b),
      Site.tree D = rTree p (Site.tree S) := by
  obtain ⟨hb,ht,lab,ar,F,A,sz,two,R,idx,caps,charge,mode⟩ := S
  have C' := starRefinement_aux_moveCommon p C
  have hb' : rBag p b ∈ (rTree p T).bags := List.mem_map_of_mem hb
  obtain ⟨D,hd,ha⟩ := starRefinement_aux_moveRouting p R
  have cap (d) (hd' : d ∈ sideList two) : ∃ X : CapData n D idx d,
      Realizes.bag X = rBag p (Realizes.bag (caps d hd')) :=
    starRefinement_aux_moveRealizes p (starRefinement_aux_moveArm p h hd idx d)
      (starRefinement_aux_moveNew p h b d) (caps d hd')
  choose caps' hc using cap
  refine ⟨Site.mk hb' (Common.topology C') (Common.labelling C') (Common.arity C')
    (starRefinement_aux_moveFrame p F) A sz two D idx caps' ?_ ?_,?_⟩
  · obtain ⟨j,hj,hj'⟩ := charge
    exact ⟨rLink p j,starRefinement_aux_moveChosen p hj,(starRefinement_aux_moveOld p _ _).mpr hj'⟩
  · rcases mode with m | ⟨t,u,hu,j,hj,k,hk,ne⟩
    · exact .inl m
    exact .inr ⟨t,u,hu,rLink p j,starRefinement_aux_moveChosen p hj,
      rLink p k,starRefinement_aux_moveChosen p hk,p.links.injective.ne ne⟩
  refine starRefinement_aux_moveSiteTree p _ _ h rfl ?_ ?_
  · intro d hd'
    change Drawn.bag (drawAll D idx caps' (Common.labelling C') hb') d =
      rBag p (Drawn.bag (drawAll R idx caps lab hb) d)
    rcases List.mem_cons.mp hd' with rfl | hm
    · exact (drawAll_middle D idx caps' _ _).trans ((starRefinement_aux_moveMid p h hd idx two).trans
        (congrArg (rBag p) (drawAll_middle R idx caps lab hb).symm))
    · rw [drawAll_side D idx caps' _ _ d hm,drawAll_side R idx caps _ _ d hm,hc]
  · intro j
    change GroupOptimization.StarRefinement.moveLink (p.bags b.id)
      (newBagId (rTree p T) (rBag p b) (Rerouting.attachPart D (rLink p j))) (rLink p j) =
      rLink p (GroupOptimization.StarRefinement.moveLink b.id
        (newBagId T b (Rerouting.attachPart R j)) j)
    rw [starRefinement_aux_moveNew p h,starRefinement_aux_moveAttach p ha (lab.1 b hb).1,
      starRefinement_aux_redirect]

private theorem starRefinement_aux_freshPerm {base : ℕ} (f : Equiv.Perm ℕ)
    (hf : ∀ i, i < base → f i = i) (xs : List ℕ) :
    ∃ g : Equiv.Perm ℕ, (∀ i, i < base → g i = i) ∧ (∀ i ∈ xs, g i = f i) ∧
      ∀ i, i < 6 → g (nextBlock xs base + i) = nextBlock (xs.map f) base + i := by
  let s := nextBlock xs base
  let t := nextBlock (xs.map f) base
  have left : base ≤ s := Nat.le_add_right ..
  have right : base ≤ t := Nat.le_add_right ..
  let keep := List.range base ++ xs
  let new := (List.range 6).map (s + ·)
  let g := fun i ↦ if i ∈ keep then f i else t + (i-s)
  have old (x) (hx : x ∈ keep) : g x = f x := ite_eq_left hx
  have fresh (i : ℕ) (hi : i < 6) : g (s + i) = t + i := by
    have h : s+i ∉ keep := by
      rw [List.mem_append,List.mem_range]
      exact not_or.mpr ⟨by omega,block_fresh xs base hi⟩
    simp [g,h]
  have disj (x) (hx : x ∈ keep) (i : ℕ) (hi : i < 6) : g x ≠ g (s+i) := by
    rw [old x hx,fresh _ hi]
    intro eq
    rcases List.mem_append.mp hx with hx|hx
    · have hh := hf x (List.mem_range.mp hx)
      have := List.mem_range.mp hx
      omega
    · exact block_fresh (xs.map f) base hi
        (eq ▸ (List.mem_map_of_mem (f := f) hx) : t+i ∈ xs.map f)
  have inj : ∀ x ∈ keep ++ new, ∀ y ∈ keep ++ new, g x = g y → x = y := by
    intro x hx y hy eq
    rcases List.mem_append.mp hx with a|a
    · rcases List.mem_append.mp hy with b|b
      · rw [old x a,old y b] at eq
        exact f.injective eq
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp b
        exact (disj x a i (List.mem_range.mp hi) eq).elim
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      rcases List.mem_append.mp hy with b|b
      · exact (disj y b i (List.mem_range.mp hi) eq.symm).elim
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
      rw [fresh i (List.mem_range.mp hi),fresh j (List.mem_range.mp hj)] at eq
      exact congrArg (s + ·) (Nat.add_left_cancel eq)
  obtain ⟨q,hq⟩ := starRefinement_aux_extend _ _ inj
  have fixed (x) (hx : x ∈ keep) := (hq _ (List.mem_append_left new hx)).trans (old _ hx)
  exact ⟨q,fun i h ↦ (fixed _ (List.mem_append_left _ (List.mem_range.mpr h))).trans (hf i h),
    fun i h ↦ fixed i (List.mem_append_right _ h),fun i h ↦
      (hq _ (List.mem_append_right _ (List.mem_map_of_mem (f := (s + ·)) (List.mem_range.mpr h)))).trans
        (fresh i h)⟩

def starRefinement_aux_agree (p q : starRefinement_aux_names n) (T : RtTree) : Prop :=
  (∀ i ∈ T.bags.map StarRefinement.Bag.id, q.bags i = p.bags i) ∧
  (∀ i ∈ T.links.map StarRefinement.Link.id, q.links i = p.links i) ∧
  (∀ i ∈ T.bags.flatMap bagRecord, q.keys i = p.keys i)

private theorem starRefinement_aux_records (T : RtTree) :
    (rTree p T).bags.flatMap bagRecord = (T.bags.flatMap bagRecord).map p.keys := by
  simp only [starRefinement_aux_moveTree,List.flatMap_map,List.map_flatMap,
    Function.comp_def,bagRecord,List.map_ofFn]
  rfl

private theorem starRefinement_aux_agreeBag {q : starRefinement_aux_names n}
    (h : starRefinement_aux_agree p q T) (hb : b ∈ T.bags) :
    rBag q b = rBag p b := by
  have he : q.keys ∘ b.label = p.keys ∘ b.label := funext fun i ↦
    h.2.2 _ (List.mem_flatMap.mpr ⟨b,hb,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
  unfold starRefinement_aux_moveBag
  rw [he,h.1 _ (List.mem_map_of_mem (f := StarRefinement.Bag.id) hb)]

private theorem starRefinement_aux_keyRecord (ht : T.topology) (hl : T.labelling n)
    (hj : l ∈ T.links) {i : ℕ} (hi : i ∈ l.keys) : i ∈ T.bags.flatMap bagRecord := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (ht.2.2.2.1 _ hj).1
  obtain ⟨j,hj'⟩ := (hl.2.2.2.2 _ hx i (hl.2.2.2.1 _ hj i hi)).mpr ⟨l,hj,.inl he,hi⟩
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_ofFn.mpr ⟨j,hj'⟩⟩

private theorem starRefinement_aux_agreeLink {q : starRefinement_aux_names n}
    (h : starRefinement_aux_agree p q T) (ht : T.topology) (hl : T.labelling n)
    (hj : l ∈ T.links) : rLink q l = rLink p l := by
  obtain ⟨h1,h2,_⟩ := ht.2.2.2.1 _ hj
  have he : l.keys.map q.keys = l.keys.map p.keys :=
    List.map_congr_left fun i hi ↦ h.2.2 i (starRefinement_aux_keyRecord ht hl hj hi)
  unfold starRefinement_aux_moveLink
  rw [he,h.1 _ h1,h.1 _ h2,h.2.1 _ (List.mem_map_of_mem (f := StarRefinement.Link.id) hj)]

private theorem starRefinement_aux_agreeTree {q : starRefinement_aux_names n}
    (h : starRefinement_aux_agree p q T) (ht : T.topology) (hl : T.labelling n) :
    rTree q T = rTree p T := by
  unfold starRefinement_aux_moveTree
  exact congrArg₂ StarRefinement.SumTree.mk
    (List.map_congr_left fun _ hb ↦ starRefinement_aux_agreeBag p h hb)
    (List.map_congr_left fun _ hj ↦ starRefinement_aux_agreeLink p h ht hl hj)

private theorem starRefinement_aux_allocate (ht : T.topology) (hl : T.labelling n) :
    ∃ q, starRefinement_aux_agree p q T ∧ starRefinement_aux_blocksAgree q T := by
  obtain ⟨b,_,hb,bf⟩ := starRefinement_aux_freshPerm (base := 0) p.bags (by simp)
    (T.bags.map StarRefinement.Bag.id)
  obtain ⟨l,_,hL,lf⟩ := starRefinement_aux_freshPerm (base := 0) p.links (by simp)
    (T.links.map StarRefinement.Link.id)
  obtain ⟨k,fix,hk,kf⟩ := starRefinement_aux_freshPerm p.keys p.fixed (T.bags.flatMap bagRecord)
  let q : starRefinement_aux_names n := ⟨b,l,k,fix⟩
  have a : starRefinement_aux_agree p q T := ⟨hb,hL,hk⟩
  refine ⟨q,a,?_⟩
  unfold starRefinement_aux_blocksAgree
  rw [starRefinement_aux_agreeTree p a ht hl]
  unfold nextBag nextLink nextKey
  rw [starRefinement_aux_moveBagIds,starRefinement_aux_moveLinkIds,starRefinement_aux_records]
  exact ⟨bf,lf,kf⟩

open private ActiveBag.frame Site.mid_eq StrongMiddle.graphic Common.fixed Common.oldIds Fusion.absorb
  Fusion.kept_id Fusion.mid Fusion.cap Fusion.link Fusion.bare fuse_bags fuse_links
  pending pending_bound endId move_endId pending_redraw
  from GroupOptimization.TU.StarRefinement

private theorem starRefinement_aux_pendingFuse (C : Common n O T) (F : Fusion n O T) :
    pending O (Fusion.tree F) ⊆ pending O T := by
  rintro z ⟨l,hl,id,old,len,b,hb,hco,he⟩
  obtain ⟨j,hj,_,rfl⟩ := (fuse_links (Common.topology C) (Fusion.cap F)
    (Fusion.mid F) (Fusion.out F) (Fusion.link F) _).mp hl
  rcases (fuse_bags (Common.topology C) (Fusion.cap F) (Fusion.mid F) (Fusion.out F)
      (Fusion.link F) _).mp hb with rfl | ⟨h,hc,hm⟩
  · exact (Bool.noConfusion (show false = true from hco))
  · have ne := (Fusion.kept_id F C h hc hm).2
    rw [move_endId,GroupOptimization.StarRefinement.moveEnd] at he
    split at he
    · exact (ne he).elim
    · exact ⟨j,hj,id,old,len,b,h,hco,he⟩

def starRefinement_aux_survives (O T : RtTree) : Prop :=
  ∀ x ∈ O.bags, O.marked x → ∃ y ∈ T.bags, y.id = x.id ∧ (y.isCographic → 7 ≤ y.edges)

private theorem starRefinement_aux_survivesStart (ho : O.proper n) :
    starRefinement_aux_survives O O := by
  rintro x hx ⟨_,l,hl,hi,ha⟩
  obtain ⟨M,_,ends⟩ := ho.2.2.1 x hx
  have h := ends l hl hi
  simp only [StarRefinement.ProperEnd,ha] at h
  exact ⟨x,hx,rfl,fun _ ↦ h.1⟩

private theorem starRefinement_aux_survivesStep (h : starRefinement_aux_survives O T)
    (e : starRefinement_aux_event n O T U) : starRefinement_aux_survives O U := by
  intro x hx hm
  obtain ⟨y,hy,id,sz⟩ := h x hx hm
  rcases e with ⟨C,⟨b,S,rfl⟩ | ⟨b,hb,⟨B⟩,D,rfl⟩ | ⟨F,rfl⟩⟩
  · by_cases eq : y = b
    · subst y
      refine ⟨Site.piece S Part.middle,(Site.bags S _).mpr
        (.inl ⟨Part.middle,List.mem_cons_self,rfl⟩),?_,?_⟩
      · rw [Site.mid_eq S]
        exact id
      · intro hg
        exact (Bool.noConfusion ((StrongMiddle.graphic (Site.strong_middle S)).symm.trans hg))
    exact ⟨y,(Site.bags S _).mpr (.inr ⟨hy,eq⟩),id,sz⟩
  · have bags := (normalized_display_at C hb B D).2.2.2
    by_cases eq : y = b
    · subst y
      exact ⟨_,(bags _).mpr (.inl rfl),id,fun _ ↦ sz (Frame.models (ActiveBag.frame B)).1⟩
    exact ⟨y,(bags _).mpr (.inr ⟨hy,eq⟩),id,sz⟩
  · have bags := fuse_bags (Common.topology C) (Fusion.cap F) (Fusion.mid F) (Fusion.out F)
      (Fusion.link F)
    have ne : y ≠ Fusion.cap F := by
      rintro rfl
      obtain ⟨v,H,e,_,he,_⟩ := Fusion.bare F
      have := sz (by simp [StarRefinement.Bag.isCographic,e])
      omega
    by_cases eq : y = Fusion.mid F
    · subst y
      exact ⟨Fusion.out F,(bags _).mpr (.inl rfl),id,
        fun he ↦ (Bool.noConfusion (show false = true from he))⟩
    exact ⟨y,(bags _).mpr (.inr ⟨hy,ne,eq⟩),id,sz⟩

theorem starRefinement_aux_recordHistory (ho : O.proper n)
    (ev : Relation.ReflTransGen (starRefinement_aux_event n O) O T) :
    starRefinement_aux_survives O T ∧
    ∃ s j, StarRefinement.History n O (fun _ _ ↦ True) T s j ∧
      s + (pending O T).ncard ≤ O.triangleIncidences := by
  induction ev with
  | refl =>
    exact ⟨starRefinement_aux_survivesStart ho,0,0,.start trivial,
      by simpa using (pending_bound O O ho.1).2⟩
  | @tail T U _ e ih =>
    obtain ⟨h,s,j,hist,bound⟩ := ih
    refine ⟨starRefinement_aux_survivesStep h e,?_⟩
    have fin := Set.Finite.subset (Finset.finite_toSet _) (pending_bound O T (Common.topology e.1)).1
    rcases e with ⟨C,⟨b,S,rfl⟩ | ⟨b,hb,⟨B⟩,D,rfl⟩ | ⟨F,rfl⟩⟩
    · have drop := Site.decreases S (Common.oldIds C)
      exact ⟨s+1,j+1,.split hist (Site.split S) (by omega) trivial,by omega⟩
    · let c := GroupOptimization.StarRefinement.redraw b (FinalDisplay.graph D) (FinalDisplay.sign D)
      have co : b.isCographic = c.isCographic := (Frame.models (ActiveBag.frame B)).1
      have incl := pending_redraw (O := O) (T := T) (b := b) (c := c) rfl co
      exact ⟨s,j+1,.display hist (normalized_display_at C hb B D).1 (by omega) trivial,
        (Nat.add_le_add_left (Set.ncard_le_ncard incl fin) _).trans bound⟩
    · exact ⟨s,j+1,.absorb hist (Fusion.absorb F C) (by omega) trivial,
        (Nat.add_le_add_left (Set.ncard_le_ncard (starRefinement_aux_pendingFuse C F) fin) _).trans bound⟩

private theorem starRefinement_aux_agreeOld {q : starRefinement_aux_names n} (ho : O.proper n)
    (ev : Relation.ReflTransGen (starRefinement_aux_event n O) O T) (C : Common n O T)
    (h : starRefinement_aux_agree p q T) : starRefinement_aux_agree p q O := by
  obtain ⟨surv,s,j,hist,_⟩ := starRefinement_aux_recordHistory ho ev
  refine ⟨?_,fun i hi ↦ h.2.1 _ (Common.oldIds C i hi),?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    apply h.1
    by_cases hm : O.marked x
    · obtain ⟨y,hy,he,_⟩ := surv x hx hm
      exact List.mem_map.mpr ⟨y,hy,he⟩
    · exact List.mem_map_of_mem (Common.fixed C x hx hm).1
  · intro i hi
    by_cases hr : i < n
    · exact (q.fixed i hr).trans (p.fixed i hr).symm
    obtain ⟨x,hx,hix⟩ := List.mem_flatMap.mp hi
    obtain ⟨l,hl,_,him⟩ := (ho.2.1.2.2.2.2 x hx i (le_of_not_gt hr)).mp
      (List.mem_ofFn.mp hix)
    obtain ⟨k,hk,_,eq,_⟩ := hist.oldLinks ho.1 ho.2.1 l hl
    exact h.2.2 i (starRefinement_aux_keyRecord (Common.topology C) (Common.labelling C)
      hk (by rwa [eq]))

theorem starRefinement_aux_moveEvents (ho : O.proper n)
    (ev : Relation.ReflTransGen (starRefinement_aux_event n O) O T) :
    ∃ q, starRefinement_aux_agree p q O ∧
      Relation.ReflTransGen (starRefinement_aux_event n (rTree p O)) (rTree p O) (rTree q T) := by
  induction ev with
  | refl => exact ⟨p,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,.refl⟩
  | @tail T U path e ih =>
    obtain ⟨q,hq,events⟩ := ih
    obtain ⟨r,hr,free⟩ := starRefinement_aux_allocate q (Common.topology e.1) (Common.labelling e.1)
    have same := starRefinement_aux_agreeOld q ho path e.1 hr
    have orig : starRefinement_aux_agree p r O :=
      ⟨fun i h ↦ (same.1 i h).trans (hq.1 i h),
        fun i h ↦ (same.2.1 i h).trans (hq.2.1 i h),
        fun i h ↦ (same.2.2 i h).trans (hq.2.2 i h)⟩
    rw [← starRefinement_aux_agreeTree q hr (Common.topology e.1) (Common.labelling e.1)] at events
    refine ⟨r,orig,events.tail ?_⟩
    rw [← starRefinement_aux_agreeTree p orig ho.1 ho.2.1]
    refine ⟨starRefinement_aux_moveCommon r e.1,?_⟩
    rcases e with ⟨C,⟨b,S,rfl⟩ | ⟨b,hb,h,D,rfl⟩ | ⟨F,rfl⟩⟩
    · obtain ⟨S',he⟩ := starRefinement_aux_moveSite r C free S
      exact .inl ⟨_,S',he.symm⟩
    · obtain ⟨D',he⟩ := starRefinement_aux_moveDisplay r D
      refine .inr (.inl ⟨rBag r b,List.mem_map_of_mem hb,starRefinement_aux_moveActive r h,D',?_⟩)
      rw [starRefinement_aux_moveRedraw,he]
    · obtain ⟨F',he⟩ := starRefinement_aux_moveFusion r F
      exact .inr (.inr ⟨F',he.symm⟩)

theorem starRefinement_aux_sourceAgree {q : starRefinement_aux_names n} {S : SignedTree}
    (hs : S.Labelled n) (h : starRefinement_aux_agree p q (starRefinement_aux_tree S)) :
    nTree q S = nTree p S := by
  unfold starRefinement_aux_nameTree
  congr 1
  · apply List.map_congr_left
    intro b hb
    have he := starRefinement_aux_agreeBag p h
      (b := starRefinement_aux_bag b) (List.mem_map_of_mem hb)
    have id := congrArg StarRefinement.Bag.id he
    change q.bags b.id = p.bags b.id at id
    have eq : q.keys ∘ b.label = p.keys ∘ b.label := by
      funext i
      exact h.2.2 _ (List.mem_flatMap.mpr ⟨starRefinement_aux_bag b,List.mem_map_of_mem hb,
        List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
    unfold starRefinement_aux_nameBag
    rw [id,eq]
  · apply List.map_congr_left
    intro l hl
    exact congrArg starRefinement_aux_back (starRefinement_aux_agreeLink p h
      (starRefinement_aux_topology hs) (starRefinement_aux_labelling hs)
      (l := starRefinement_aux_link l) (List.mem_map_of_mem hl))

end StarTransport
end GroupOptimization.DeltaModularIP
end

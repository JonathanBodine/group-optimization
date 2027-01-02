import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.CertifiedCheapSurvivingSubgraphsHelpers
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.IntegralPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

section

open GroupSFM GroupSFM.Machine Graphic.Grid

/-! ### Dijkstra's algorithm on a numbered network

The settled set and its paths suffice as state. Recomputing the tentative
distances from the arc lists keeps rational registers out of the loop state.
-/

structure multiplicativeWeights_aux_Table (n m : ℕ) where
  seen : Finset (Fin n)
  paths : Fin n → List (Fin m)

section

variable (D : NetworkOpt.Digraph Unit n m) (w : Fin m → ℚ)
  (s : Fin n) (T : multiplicativeWeights_aux_Table n m)

def multiplicativeWeights_aux_front (e : Fin m) := D.tail e ∈ T.seen ∧ D.head e ∉ T.seen

def multiplicativeWeights_aux_dist (e : Fin m) :=
  ((T.paths (D.tail e)).map w).sum + w e

def multiplicativeWeights_aux_best (e : Fin m) :=
  multiplicativeWeights_aux_front D T e ∧ ∀ j, multiplicativeWeights_aux_front D T j → multiplicativeWeights_aux_dist D w T e ≤ multiplicativeWeights_aux_dist D w T j

def multiplicativeWeights_aux_settle (e : Fin m) : multiplicativeWeights_aux_Table n m :=
  ⟨insert (D.head e) T.seen,
    fun v ↦ if v = D.head e then T.paths (D.tail e) ++ [e] else T.paths v⟩

def multiplicativeWeights_aux_advance :=
  if h : ∃ e, multiplicativeWeights_aux_best D w T e then multiplicativeWeights_aux_settle D T (pick h) else T

def multiplicativeWeights_aux_search (r : ℕ) : multiplicativeWeights_aux_Table n m :=
  (multiplicativeWeights_aux_advance D w)^[r] ⟨{s},fun _ ↦ []⟩

theorem multiplicativeWeights_aux_length (r : ℕ) (v : Fin n) :
    ((multiplicativeWeights_aux_search D w s r).paths v).length ≤ r := by
  induction r generalizing v with
  | zero => simp [multiplicativeWeights_aux_search]
  | succ r ih =>
    rw [multiplicativeWeights_aux_search,Function.iterate_succ_apply']
    change ((multiplicativeWeights_aux_advance D w (multiplicativeWeights_aux_search D w s r)).paths v).length ≤ _
    unfold multiplicativeWeights_aux_advance
    split
    · simp only [multiplicativeWeights_aux_settle]
      split
      · simp [ih]
      exact (ih v).trans (Nat.le_succ _)
    exact (ih v).trans (Nat.le_succ _)

def multiplicativeWeights_aux_valid :=
  s ∈ T.seen ∧ ∀ v ∈ T.seen,
    Follows D s (T.paths v) v ∧ ∀ p, Follows D s p v →
      ((T.paths v).map w).sum ≤ (p.map w).sum

private theorem multiplicativeWeights_aux_cross (hw : 0 ≤ w) (h : multiplicativeWeights_aux_valid D w s T)
    {v : Fin n} {p : List (Fin m)} (hp : Follows D s p v) (hv : v ∉ T.seen) :
    ∃ e, multiplicativeWeights_aux_front D T e ∧ multiplicativeWeights_aux_dist D w T e ≤ (p.map w).sum := by
  induction p using List.reverseRecOn generalizing v with
  | nil => exact (hv ((show s = v from hp) ▸ h.1)).elim
  | append_singleton p e ih =>
    obtain ⟨t,ht,hf⟩ := (follows_append p [e]).mp hp
    obtain ⟨rfl,rfl⟩ : D.tail e = t ∧ D.head e = v := hf
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    by_cases hb : D.tail e ∈ T.seen
    · exact ⟨e,⟨hb,hv⟩,add_le_add ((h.2 _ hb).2 p ht) le_rfl⟩
    obtain ⟨f,ff,b⟩ := ih ht hb
    exact ⟨f,ff,b.trans (le_add_of_nonneg_right (hw e))⟩

theorem multiplicativeWeights_aux_invariant (hw : 0 ≤ w) (r : ℕ) :
    let A := multiplicativeWeights_aux_search D w s r
    multiplicativeWeights_aux_valid D w s A ∧ (r ≤ A.seen.card ∨ ¬ ∃ e, multiplicativeWeights_aux_best D w A e) := by
  induction r with
  | zero =>
    refine ⟨⟨mem_singleton_self _,fun v hv ↦ ?_⟩,.inl (Nat.zero_le _)⟩
    obtain rfl := mem_singleton.mp hv
    refine ⟨rfl,fun p _ ↦ ?_⟩
    exact List.sum_nonneg fun i hi ↦ by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
      exact hw e
  | succ r ih =>
    let A := multiplicativeWeights_aux_search D w s r
    obtain ⟨h,b⟩ := ih
    have eq : multiplicativeWeights_aux_search D w s (r+1) = multiplicativeWeights_aux_advance D w A := Function.iterate_succ_apply' ..
    rw [eq,multiplicativeWeights_aux_advance]
    split
    next hex =>
      let e := pick hex
      have he : multiplicativeWeights_aux_best D w A e := pick_spec hex
      refine ⟨⟨mem_insert_of_mem h.1, fun v hv ↦ ?_⟩,.inl ?_⟩
      · change v ∈ insert (D.head e) A.seen at hv
        change Follows D s ((multiplicativeWeights_aux_settle D A e).paths v) v ∧
          ∀ p, Follows D s p v → (((multiplicativeWeights_aux_settle D A e).paths v).map w).sum ≤ (p.map w).sum
        by_cases hv' : v = D.head e
        · subst v
          simp only [multiplicativeWeights_aux_settle,ite_true]
          refine ⟨(follows_append _ _).mpr ⟨_,(h.2 _ he.1.1).1,rfl,rfl⟩,fun p hp ↦ ?_⟩
          obtain ⟨j,fj,bj⟩ := multiplicativeWeights_aux_cross D w s A hw h hp he.1.2
          simpa only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
            multiplicativeWeights_aux_dist] using (he.2 _ fj).trans bj
        · simp only [multiplicativeWeights_aux_settle,ite_eq_right hv']
          exact h.2 _ ((mem_insert.mp hv).resolve_left hv')
      · change r + 1 ≤ (insert (D.head e) A.seen).card
        rw [card_insert_of_notMem he.1.2]
        exact Nat.succ_le_succ (b.resolve_right (not_not.mpr hex))
    next no => exact ⟨h,.inr no⟩

theorem multiplicativeWeights_aux_shortest (hw : 0 ≤ w) :
    let A := multiplicativeWeights_aux_search D w s n
    multiplicativeWeights_aux_valid D w s A ∧ ∀ v p, Follows D s p v → v ∈ A.seen := by
  let A := multiplicativeWeights_aux_search D w s n
  obtain ⟨h,b⟩ := multiplicativeWeights_aux_invariant D w s hw n
  refine ⟨h,fun v p hp ↦ ?_⟩
  rcases b with big|stop
  · have : A.seen = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa [A] using big))
    change v ∈ A.seen
    rw [this]
    exact mem_univ _
  by_contra hv
  obtain ⟨e,fe,_⟩ := multiplicativeWeights_aux_cross D w s A hw h hp hv
  obtain ⟨j,hj,bj⟩ := exists_min_image (univ.filter (multiplicativeWeights_aux_front D A)) (multiplicativeWeights_aux_dist D w A)
    ⟨e,mem_filter.mpr ⟨mem_univ _,fe⟩⟩
  exact stop ⟨j,(mem_filter.mp hj).2,fun i hi ↦ bj i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

end

def multiplicativeWeights_aux_encode (A : multiplicativeWeights_aux_Table n m) :=
  Value.vec n fun v ↦ .pair (.bit (decide (v ∈ A.seen))) (.pathIds (A.paths v))

end

section

open GroupSFM GroupSFM.Machine Graphic.Grid

variable {Ω : Type*} {E : Env Ω} {N M : Ω → ℕ}
  {D : ∀ i, NetworkOpt.Digraph Unit (N i) (M i)} {w : ∀ i, Fin (M i) → ℚ}
  {s : ∀ i, Fin (N i)} {T : ∀ i, multiplicativeWeights_aux_Table (N i) (M i)}
  (ht : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
  (hh : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
  (hw : SP E (fun i ↦ .rats (w i)))
  (ha : SP E (fun i ↦ multiplicativeWeights_aux_encode (T i)))

include ht hh ha in
private theorem multiplicativeWeights_aux_frontCode {e : ∀ i, Fin (M i)}
    (he : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (multiplicativeWeights_aux_front (D i) (T i) (e i)))) :=
  ((ha.get (ht.get he)).fst.conj (ha.get (hh.get he)).fst.neg).iff fun _ ↦ Iff.rfl

include ht hw ha in
private theorem multiplicativeWeights_aux_distCode {e : ∀ i, Fin (M i)}
    (he : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .rat (multiplicativeWeights_aux_dist (D i) (w i) (T i) (e i))) :=
  ((ha.get (ht.get he)).snd.pathSum hw).addQ (hw.entry he)

include ht hh hw ha in
theorem multiplicativeWeights_aux_bestCode {e : ∀ i, Fin (M i)}
    (he : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (multiplicativeWeights_aux_best (D i) (w i) (T i) (e i)))) := by
  have hd := multiplicativeWeights_aux_distCode ht hw ha he
  let R := fun i j ↦ multiplicativeWeights_aux_front (D i) (T i) j →
    multiplicativeWeights_aux_dist (D i) (w i) (T i) (e i) ≤ multiplicativeWeights_aux_dist (D i) (w i) (T i) j
  refine ((multiplicativeWeights_aux_frontCode ht hh ha he).conj (ht.len.all (R := R) fun _ l j ↦ ?_)).iff
    fun _ ↦ Iff.rfl
  exact (multiplicativeWeights_aux_frontCode (ht.pull l) (hh.pull l) (ha.pull l) j).imp
    ((hd.pull l).leQ (multiplicativeWeights_aux_distCode (ht.pull l) (hw.pull l) (ha.pull l) j))

include ht hh hw ha in
theorem multiplicativeWeights_aux_advanceCode :
    SP E (fun i ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_advance (D i) (w i) (T i))) := by
  let B := fun i ↦ multiplicativeWeights_aux_best (D i) (w i) (T i)
  have test := ht.len.any (R := B) fun _ l j ↦
    multiplicativeWeights_aux_bestCode (ht.pull l) (hh.pull l) (hw.pull l) (ha.pull l) j
  refine test.branchOn ?_ ?_
  · intro F r
    let e := fun i : {i // ∃ j, B i j} ↦ pick i.property
    have he : SP F (fun i ↦ .idx (e i).val) :=
      (ht.len.pull r).selectIndex (R := fun i ↦ B i.val) (fun i ↦ i.property) fun _ l j ↦
        multiplicativeWeights_aux_bestCode (ht.pull (l.trans r)) (hh.pull (l.trans r)) (hw.pull (l.trans r))
          (ha.pull (l.trans r)) j
    have hx := (hh.pull r).get he
    have append : SP F (fun i ↦ .pathIds ((T i.val).paths ((D i.val).tail (e i)) ++ [e i])) :=
      ((ha.pull r).get ((ht.pull r).get he)).snd.append (Run.singleton (a := e) he)
    have new : SP F (fun i ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_settle (D i.val) (T i.val) (e i))) := by
      refine (ha.len.pull r).vec fun _ l j ↦ ?_
      have eq := j.eqFin (hx.pull l)
      have old := (ha.pull (l.trans r)).get j
      exact ((eq.disj old.fst).both (eq.ite (append.pull l) old.snd)).congr
        fun i ↦ by simp [multiplicativeWeights_aux_settle,apply_ite Value.pathIds]
    exact new.congr fun i ↦ by rw [multiplicativeWeights_aux_advance,dite_eq_left i.property]
  · intro F r
    exact (ha.pull r).congr fun i ↦ by rw [multiplicativeWeights_aux_advance,dite_eq_right i.property]

include ht hh hw in
private theorem multiplicativeWeights_aux_searchCode (hn : SP E (fun i ↦ .idx (N i)))
    (hs : SP E (fun i ↦ .idx (s i).val)) :
    SP E (fun i ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_search (D i) (w i) (s i) (N i))) := by
  let a := fun i r ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_search (D i) (w i) (s i) r)
  refine hn.fold (s := a) ?_ ⟨?_,?_⟩ ?_
  · refine hn.vec fun F l j ↦ ?_
    exact ((j.eqFin (hs.pull l)).both
      (Run.nil F fun i (e : Fin (M i.1)) ↦ .idx e.val)).congr fun i ↦ by
        simp [multiplicativeWeights_aux_search]; rfl
  · have t := hn.idx_time
    have b := (((t.mul ht.len.idx_time).add t).add (.const 1)).pull
      (fun i : Steps N ↦ i.1)
    refine WordCost.vec (t.pull Sigma.fst) (WordCost.pair (.const 1) ?_)
    refine (b.pull Sigma.fst).mono fun i ↦ ?_
    have hm := (multiplicativeWeights_aux_length (D i.1.1) (w i.1.1) (s i.1.1) i.1.2.val i.2).trans i.1.2.isLt.le
    refine (Value.list_words (w := M i.1.1) (fun a _ ↦ a.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm) hm) _
  · refine (Small.const 0).mono fun i ↦ Finset.sup_le fun v _ ↦ ?_
    exact max_le le_rfl (Value.list_width fun _ _ ↦ le_rfl)
  intro F l j z
  exact (multiplicativeWeights_aux_advanceCode (ht.pull l) (hh.pull l) (hw.pull l) z).congr fun i ↦ by
    simp only [a,multiplicativeWeights_aux_search,Function.iterate_succ_apply']

end

section

open GroupSFM GroupSFM.Machine Graphic.Grid

variable {k : ℕ} {G : Type} [AddCommGroup G] (g : Fin k ≃ G)
  (D : NetworkOpt.Digraph G n m) (w : Fin m → ℚ)

def multiplicativeWeights_aux_number : Fin (n*k) ≃ Fin n × G :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr g)

def multiplicativeWeights_aux_lift : NetworkOpt.Digraph Unit (n*k) (m*k) where
  tail e := pack (D.tail (Graphic.Grid.row e)) (Graphic.Grid.col e)
  head e := pack (D.head (Graphic.Grid.row e)) (g.symm (g (Graphic.Grid.col e) + D.gain (Graphic.Grid.row e)))
  gain _ := ()

theorem multiplicativeWeights_aux_number_tail (e : Fin (m*k)) :
    (cover D).tail (multiplicativeWeights_aux_number g e) = multiplicativeWeights_aux_number g ((multiplicativeWeights_aux_lift g D).tail e) := by
  simp [cover,multiplicativeWeights_aux_number,multiplicativeWeights_aux_lift,pack,Graphic.Grid.row,Graphic.Grid.col]

theorem multiplicativeWeights_aux_number_head (e : Fin (m*k)) :
    (cover D).head (multiplicativeWeights_aux_number g e) = multiplicativeWeights_aux_number g ((multiplicativeWeights_aux_lift g D).head e) := by
  simp [cover,multiplicativeWeights_aux_number,multiplicativeWeights_aux_lift,pack,Graphic.Grid.row,Graphic.Grid.col]

def multiplicativeWeights_aux_round (v : Fin n) :=
  multiplicativeWeights_aux_search (multiplicativeWeights_aux_lift g D) (w ∘ Graphic.Grid.row) (pack v (g.symm 0)) (n*k)

private def multiplicativeWeights_aux_bad (j : Fin (n*k)) :=
  Graphic.Grid.col j ≠ g.symm 0 ∧ j ∈ (multiplicativeWeights_aux_round g D w (Graphic.Grid.row j)).seen ∧
    (((multiplicativeWeights_aux_round g D w (Graphic.Grid.row j)).paths j).map (w ∘ Graphic.Grid.row)).sum < 1

private def multiplicativeWeights_aux_cycle (j : Fin (n*k)) :=
  RationalWalks.extract D ⊥ (((multiplicativeWeights_aux_round g D w (Graphic.Grid.row j)).paths j).map Graphic.Grid.row)

private theorem multiplicativeWeights_aux_found (hw : 0 ≤ w) (j : Fin (n*k)) (h : multiplicativeWeights_aux_bad g D w j) :
    ∃ C : SimpleCycle D, C.arcs = multiplicativeWeights_aux_cycle g D w j ∧ C.gain ≠ 0 ∧ (C.arcs.map w).sum < 1 := by
  let q := (multiplicativeWeights_aux_round g D w (Graphic.Grid.row j)).paths j
  have f := ((multiplicativeWeights_aux_shortest (multiplicativeWeights_aux_lift g D) (w ∘ Graphic.Grid.row) (pack (Graphic.Grid.row j) (g.symm 0))
    (fun i ↦ hw (Graphic.Grid.row i))).1.2 j h.2.1).1
  have l := integralPaths_aux_follows (multiplicativeWeights_aux_number g) (multiplicativeWeights_aux_number g)
    (multiplicativeWeights_aux_number_tail g D) (multiplicativeWeights_aux_number_head g D) f
  obtain ⟨p,a⟩ := certifiedCheapSurvivingSubgraphs_aux_proj l
  have ht : (multiplicativeWeights_aux_number g (pack (Graphic.Grid.row j) (g.symm 0))) = (Graphic.Grid.row j,0) := by simp [multiplicativeWeights_aux_number,pack]
  rw [ht] at p a
  change Follows D (Graphic.Grid.row j) ((q.map (multiplicativeWeights_aux_number g)).map Prod.fst) (Graphic.Grid.row j) at p
  rw [List.map_map] at p
  rw [List.map_map (f := multiplicativeWeights_aux_number g) (g := Prod.fst)] at a
  have out : RationalWalks.Outside D ⊥ (q.map Graphic.Grid.row) := by
    refine ⟨⟨Graphic.Grid.row j,p⟩,?_⟩
    change g (Graphic.Grid.col j) = 0 + ((q.map Graphic.Grid.row).map D.gain).sum at a
    intro he
    change ((q.map Graphic.Grid.row).map D.gain).sum = 0 at he
    rw [he,zero_add] at a
    exact h.1 (g.eq_symm_apply.mpr a)
  obtain ⟨C,e,ng,sub⟩ := RationalWalks.extract_correct out
  refine ⟨C,e,ng,lt_of_le_of_lt
    (testForFixedSubgroup_aux_QuotientTest.testForFixedSubgroup_aux_subcost hw sub) ?_⟩
  rw [List.map_map]
  exact h.2.2

private theorem multiplicativeWeights_aux_charged (hw : 0 ≤ w) (h : ¬ ∃ j, multiplicativeWeights_aux_bad g D w j)
    (C : SimpleCycle D) (hc : C.gain ≠ 0) : 1 ≤ (C.arcs.map w).sum := by
  by_contra! lt
  obtain ⟨l,fl,pl⟩ := certifiedCheapSurvivingSubgraphs_aux_lift
    (show Follows D C.start C.arcs C.start from C.closed ▸ C.follows) 0
  rw [zero_add] at fl
  have ft (e : Fin m × G) :
      (multiplicativeWeights_aux_lift g D).tail ((multiplicativeWeights_aux_number g).symm e) = (multiplicativeWeights_aux_number g).symm ((cover D).tail e) := by
    apply (multiplicativeWeights_aux_number g).injective
    rw [← multiplicativeWeights_aux_number_tail,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have fh (e : Fin m × G) :
      (multiplicativeWeights_aux_lift g D).head ((multiplicativeWeights_aux_number g).symm e) = (multiplicativeWeights_aux_number g).symm ((cover D).head e) := by
    apply (multiplicativeWeights_aux_number g).injective
    rw [← multiplicativeWeights_aux_number_head,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have p := integralPaths_aux_follows _ _ ft fh fl
  let j := pack C.start (g.symm C.gain)
  change Follows (multiplicativeWeights_aux_lift g D) (pack C.start (g.symm 0)) (l.map (multiplicativeWeights_aux_number g).symm) j at p
  obtain ⟨a,b⟩ := multiplicativeWeights_aux_shortest (multiplicativeWeights_aux_lift g D) (w ∘ Graphic.Grid.row) (pack C.start (g.symm 0))
    (fun i ↦ hw (Graphic.Grid.row i))
  have seen := b j _ p
  apply h
  refine ⟨j,?_⟩
  have jr : Graphic.Grid.row j = C.start := row_pack ..
  have jc : Graphic.Grid.col j = g.symm C.gain := col_pack ..
  unfold multiplicativeWeights_aux_bad
  rw [jr,jc]
  refine ⟨fun e ↦ hc (g.symm.injective e),seen,((a.2 j seen).2 _ p).trans_lt ?_⟩
  have eq : Graphic.Grid.row ∘ (multiplicativeWeights_aux_number g (n := m)).symm = Prod.fst := by
    funext e
    simp [Graphic.Grid.row,multiplicativeWeights_aux_number]
  rw [List.map_map,Function.comp_assoc,eq,← List.map_map,pl]
  exact lt

end

section

open GroupSFM GroupSFM.Machine Graphic.Grid

variable {Ω : Type*} {E : Env Ω} {N M K : Ω → ℕ} {G : Ω → Type}
  [∀ i, AddCommGroup (G i)] {g : ∀ i, Fin (K i) ≃ G i}
  {D : ∀ i, NetworkOpt.Digraph (G i) (N i) (M i)} {w : ∀ i, Fin (M i) → ℚ}
  (hn : SP E (fun i ↦ .idx (N i)))
  (ht : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
  (hh : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
  (hg : SP E (fun i ↦ .group (g i)))
  (hl : SP E (fun i ↦ .labels (g i) (D i).gain))
  (hw : SP E (fun i ↦ .rats (w i)))

include ht hh hg hl hw in
theorem multiplicativeWeights_aux_coverCode :
    SP E (fun i ↦ .indices fun a ↦ ((multiplicativeWeights_aux_lift (g i) (D i)).tail a).val) ∧
    SP E (fun i ↦ .indices fun a ↦ ((multiplicativeWeights_aux_lift (g i) (D i)).head a).val) ∧
    SP E (fun i ↦ .rats (fun a : Fin (M i * K i) ↦ w i (Graphic.Grid.row a))) := by
  have hk := hg.snd.len
  have tail : SP E (fun i ↦ .indices fun a ↦ ((multiplicativeWeights_aux_lift (g i) (D i)).tail a).val) := by
    refine (ht.len.mul hk).vec fun _ l j ↦ ?_
    have x := (ht.len.pull l).gridRow (hk.pull l) j
    have y := (hk.pull l).unpackVertex (ht.len.pull l) j
    exact (hk.pull l).packIndex ((ht.pull l).get x) y
  have head : SP E (fun i ↦ .indices fun a ↦ ((multiplicativeWeights_aux_lift (g i) (D i)).head a).val) := by
    refine (ht.len.mul hk).vec fun _ l j ↦ ?_
    have x := (ht.len.pull l).gridRow (hk.pull l) j
    have y := (hk.pull l).unpackVertex (ht.len.pull l) j
    have z := (hg.pull l).plus (Run.testForFixedSubgroup_aux_groupAt (fun i : Steps (fun i ↦ M i * K i) ↦ g i.1) y)
      ((hl.pull l).get x)
    exact (hk.pull l).packIndex ((hh.pull l).get x) z
  have cost : SP E (fun i ↦ .rats (fun a : Fin (M i * K i) ↦ w i (Graphic.Grid.row a))) :=
    (ht.len.mul hk).vector fun _ l j ↦
      (hw.pull l).entry ((ht.len.pull l).gridRow (hk.pull l) j)
  exact ⟨tail,head,cost⟩

include hn ht hh hg hl hw in
private theorem multiplicativeWeights_aux_searchFromCode {v : ∀ i, Fin (N i)}
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ multiplicativeWeights_aux_encode
      (multiplicativeWeights_aux_round (g i) (D i) (w i) (v i))) := by
  obtain ⟨tail,head,cost⟩ := multiplicativeWeights_aux_coverCode ht hh hg hl hw
  have hk := hg.snd.len
  exact multiplicativeWeights_aux_searchCode tail head cost (hn.mul hk)
    (hk.packIndex hv hg.fst)

include hn ht hh hg hl hw in
private theorem multiplicativeWeights_aux_roundCode :
    SP E (fun i ↦ .vec (N i) fun v ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_round (g i) (D i) (w i) v)) := by
  exact hn.vec fun _ l v ↦ multiplicativeWeights_aux_searchFromCode (hn.pull l) (ht.pull l) (hh.pull l)
    (hg.pull l) (hl.pull l) (hw.pull l) v

variable (ha : SP E (fun i ↦ .vec (N i) fun v ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_round (g i) (D i) (w i) v)))
  {j : ∀ i, Fin (N i * K i)} (hj : SP E (fun i ↦ .idx (j i).val))

include ha hg hj hw in
private theorem multiplicativeWeights_aux_badCode : SP E (fun i ↦ .bit (decide (multiplicativeWeights_aux_bad (g i) (D i) (w i) (j i)))) := by
  have hk := hg.snd.len
  have x := ha.len.gridRow hk hj
  have y := hk.unpackVertex ha.len hj
  have q := (ha.get x).get hj
  have cost : SP E (fun i ↦ .rats (fun a : Fin (M i * K i) ↦ w i (Graphic.Grid.row a))) :=
    (hw.len.mul hk).vector fun _ l z ↦
      (hw.pull l).entry ((hw.len.pull l).gridRow (hk.pull l) z)
  exact ((y.eqFin hg.fst).neg.conj (q.fst.conj ((q.snd.pathSum cost).ltQ (Run.oneQ E)))).iff
    fun _ ↦ Iff.rfl

include ha hg hj ht hl in
private theorem multiplicativeWeights_aux_cycleCode :
    SP E (fun i ↦ .pathIds (multiplicativeWeights_aux_cycle (g i) (D i) (w i) (j i))) := by
  have hk := hg.snd.len
  have q := ((ha.get (ha.len.gridRow hk hj)).get hj).snd
  have ids : SP E (fun i ↦ .indices fun a : Fin (M i * K i) ↦ (Graphic.Grid.row a).val) :=
    (ht.len.mul hk).vec fun _ l a ↦ (ht.len.pull l).gridRow (hk.pull l) a
  have mask : SP E (fun i ↦ .mask (Toll.mask (g i) ⊥)) := by
    refine hk.mask fun _ l a ↦ (a.eqFin (hg.fst.pull l)).iff fun i ↦ ?_
    simp [Toll.mask,Equiv.eq_symm_apply]
  exact Run.testForFixedSubgroup_aux_pathExtract hg mask ht hl (q.pathMap ids)

end

section

open GroupSFM GroupSFM.Machine

abbrev multiplicativeWeights_aux_History (m : ℕ) := Σ t : ℕ, Fin t → List (Fin m)

def multiplicativeWeights_aux_push (A : multiplicativeWeights_aux_History m) (p : List (Fin m)) : multiplicativeWeights_aux_History m :=
  ⟨A.1 + 1, Fin.cons p A.2⟩

def multiplicativeWeights_aux_store (A : multiplicativeWeights_aux_History m) :=
  Value.vec A.1 fun i ↦ .pathIds (A.2 i)

section

variable {G : Type} {k : ℕ} [AddCommGroup G] (g : Fin k ≃ G)
  (D : NetworkOpt.Digraph G n m) (w : Fin m → ℚ) (a : ℚ) (B : ℕ) (A : multiplicativeWeights_aux_History m)

def multiplicativeWeights_aux_occ (v : Fin n) :=
  (univ.filter fun i ↦ v ∈ (A.2 i).map D.tail).card

def multiplicativeWeights_aux_u (v : Fin n) : ℚ := 2 ^ multiplicativeWeights_aux_occ D A v

def multiplicativeWeights_aux_total := ∑ v, multiplicativeWeights_aux_u D A v

def multiplicativeWeights_aux_y (v : Fin n) := B * multiplicativeWeights_aux_u D A v / multiplicativeWeights_aux_total D A

def multiplicativeWeights_aux_len := Toll.arcLength D w a (multiplicativeWeights_aux_y D B A)

private def multiplicativeWeights_aux_update :=
  if h : ∃ j, multiplicativeWeights_aux_bad g D (multiplicativeWeights_aux_len D w a B A) j then
    multiplicativeWeights_aux_push A (multiplicativeWeights_aux_cycle g D (multiplicativeWeights_aux_len D w a B A) (pick h))
  else A

private def multiplicativeWeights_aux_history (r : ℕ) : multiplicativeWeights_aux_History m :=
  (multiplicativeWeights_aux_update g D w a B)^[r] ⟨0,Fin.elim0⟩

private def multiplicativeWeights_aux_ok :=
  ∃ C : Fin A.1 → SimpleCycle D, ∀ i, (C i).arcs = A.2 i ∧ (C i).gain ≠ 0 ∧
    ((C i).arcs.map w).sum < a

omit [AddCommGroup G] in
theorem multiplicativeWeights_aux_pos (v : Fin n) : 0 < multiplicativeWeights_aux_u D A v := by unfold multiplicativeWeights_aux_u; positivity

omit [AddCommGroup G] in
private theorem multiplicativeWeights_aux_positive (v : Fin n) : 0 < multiplicativeWeights_aux_total D A :=
  (multiplicativeWeights_aux_pos D A v).trans_le (single_le_sum (f := multiplicativeWeights_aux_u D A) (fun x _ ↦ (multiplicativeWeights_aux_pos D A x).le)
    (mem_univ v))

omit [AddCommGroup G] in
theorem multiplicativeWeights_aux_budget : Toll.Budget (multiplicativeWeights_aux_y D B A) B := by
  refine ⟨fun v ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (multiplicativeWeights_aux_pos D A v).le)
    (multiplicativeWeights_aux_positive D A v).le,?_⟩
  simp only [multiplicativeWeights_aux_y,← Finset.sum_div,← mul_sum]
  by_cases h : multiplicativeWeights_aux_total D A = 0
  · simp [h]
  exact le_of_eq (mul_div_cancel_right₀ _ h)

omit [AddCommGroup G] in
private theorem multiplicativeWeights_aux_raised (C : SimpleCycle D) :
    multiplicativeWeights_aux_total D (multiplicativeWeights_aux_push A C.arcs) = multiplicativeWeights_aux_total D A + ∑ v ∈ C.verts, multiplicativeWeights_aux_u D A v := by
  have count (v : Fin n) : multiplicativeWeights_aux_occ D (multiplicativeWeights_aux_push A C.arcs) v =
      (if v ∈ C.verts then 1 else 0) + multiplicativeWeights_aux_occ D A v := by
    have b {r} (p : Fin r → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
    unfold multiplicativeWeights_aux_occ
    rw [b, b]
    change (∑ i : Fin (A.1+1), if v ∈ ((multiplicativeWeights_aux_push A C.arcs).2 i).map D.tail then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [multiplicativeWeights_aux_push,Fin.cons_zero,Fin.cons_succ,SimpleCycle.verts,List.mem_toFinset]
  have eq : C.verts = (univ.filter fun v ↦ v ∈ C.verts) := by ext; simp
  rw [eq,Finset.sum_filter,multiplicativeWeights_aux_total,multiplicativeWeights_aux_total,← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [multiplicativeWeights_aux_u,count,pow_add,multiplicativeWeights_aux_u]
  split <;> norm_num
  ring

omit [AddCommGroup G] in
private theorem multiplicativeWeights_aux_toll (C : SimpleCycle D) :
    (C.arcs.map (multiplicativeWeights_aux_len D w a B A)).sum =
      (C.arcs.map w).sum / a + ∑ v ∈ C.verts, multiplicativeWeights_aux_y D B A v := by
  rw [← testForFixedSubgroup_aux_Rows.testForFixedSubgroup_aux_toll_sum]
  generalize C.arcs = l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_div]
    unfold multiplicativeWeights_aux_len Toll.arcLength
    ring

omit [AddCommGroup G] in
theorem multiplicativeWeights_aux_growth (hw : 0 ≤ w) (ha : 0 < a) (hb : 0 < B) (C : SimpleCycle D)
    (short : (C.arcs.map (multiplicativeWeights_aux_len D w a B A)).sum < 1) :
    (C.arcs.map w).sum < a ∧
    multiplicativeWeights_aux_total D (multiplicativeWeights_aux_push A C.arcs) ≤ multiplicativeWeights_aux_total D A * (1 + 1 / (B : ℚ)) := by
  rw [multiplicativeWeights_aux_toll] at short
  have nn : 0 ≤ (C.arcs.map w).sum := List.sum_nonneg fun b h ↦ by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact hw _
  have hn := sum_nonneg (s := C.verts) (fun v _ ↦ (multiplicativeWeights_aux_budget D B A).1 v)
  refine ⟨(div_lt_one ha).mp (lt_of_le_of_lt (le_add_of_nonneg_right hn) short),?_⟩
  have h := lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg nn ha.le)) short
  simp only [multiplicativeWeights_aux_y,← Finset.sum_div,← mul_sum] at h
  have t := (div_lt_one (multiplicativeWeights_aux_positive D A C.start)).mp h
  rw [multiplicativeWeights_aux_raised,mul_add,mul_one,← mul_div_assoc,mul_one]
  exact add_le_add le_rfl ((le_div_iff₀ (by exact_mod_cast hb : (0:ℚ) < B)).mpr
    ((mul_comm _ _).trans_le t.le))

private theorem multiplicativeWeights_aux_invariantMW (hw : 0 ≤ w) (ha : 0 < a) (hb : 0 < B) (r : ℕ) :
    let L := multiplicativeWeights_aux_history g D w a B r
    multiplicativeWeights_aux_ok D w a L ∧ L.1 ≤ r ∧
      (L.1 = r ∨ ¬ ∃ j, multiplicativeWeights_aux_bad g D (multiplicativeWeights_aux_len D w a B L) j) ∧
      multiplicativeWeights_aux_total D L ≤ n * (1 + 1 / (B : ℚ))^r := by
  induction r with
  | zero =>
    refine ⟨⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩,le_rfl,.inl rfl,?_⟩
    have empty (v : Fin n) : multiplicativeWeights_aux_occ D (multiplicativeWeights_aux_history g D w a B 0) v = 0 := by
      exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i)
    simp [multiplicativeWeights_aux_total,multiplicativeWeights_aux_u,empty]
  | succ r ih =>
    let L := multiplicativeWeights_aux_history g D w a B r
    have eq : multiplicativeWeights_aux_history g D w a B (r+1) = multiplicativeWeights_aux_update g D w a B L :=
      Function.iterate_succ_apply' ..
    obtain ⟨ok,count,full,bd⟩ := ih
    rw [eq,multiplicativeWeights_aux_update]
    split
    next h =>
      have nn : 0 ≤ multiplicativeWeights_aux_len D w a B L :=
        fun e ↦ add_nonneg (div_nonneg (hw e) ha.le) ((multiplicativeWeights_aux_budget D B L).1 _)
      obtain ⟨C,eqC,hC,short⟩ := multiplicativeWeights_aux_found g D _ nn _ (pick_spec h)
      obtain ⟨cheap,grow⟩ := multiplicativeWeights_aux_growth D w a B L hw ha hb C short
      rw [← eqC]
      refine ⟨?_,Nat.succ_le_succ count,.inl (congrArg Nat.succ
        (full.resolve_right (not_not.mpr h))),grow.trans ?_⟩
      · obtain ⟨cs,hcs⟩ := ok
        refine ⟨Fin.cons C cs,?_⟩
        intro i
        induction i using Fin.cases with
        | zero => simpa [multiplicativeWeights_aux_push] using And.intro hC cheap
        | succ j => simpa [multiplicativeWeights_aux_push] using hcs j
      · rw [pow_succ,← mul_assoc]
        exact mul_le_mul_of_nonneg_right bd (by positivity)
    next h =>
      refine ⟨ok,count.trans (Nat.le_succ _),.inr h,bd.trans ?_⟩
      rw [pow_succ,← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end
end

section

open GroupSFM GroupSFM.Machine

theorem multiplicativeWeights_aux_exp (B n : ℕ) (hb : 0 < B) :
    (n : ℚ) * (1 + 1 / (B : ℚ))^(B*n) < 2^(3*n) := by
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have h : (1 + 1 / (B:ℝ))^B ≤ (3:ℝ) := by
    calc
      _ ≤ Real.exp (1 / B) ^ B := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ 3 := by
        rw [← Real.exp_nat_mul,mul_one_div_cancel hb'.ne']
        exact Real.exp_one_lt_three.le
  have hq : (1 + 1 / (B:ℚ))^B ≤ 3 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h
  have lt : (n:ℚ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  rw [pow_mul,pow_mul]
  calc
    _ < (2:ℚ)^n * 3^n :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt (pow_le_pow_left₀ (by positivity) hq _)
        (by positivity) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

variable {G : Type} {k : ℕ} [AddCommGroup G] (g : Fin k ≃ G)
  (D : NetworkOpt.Digraph G n m) (w : Fin m → ℚ) (a : ℚ) (B : ℕ)

private def multiplicativeWeights_aux_result (A : multiplicativeWeights_aux_History m) :=
  if A.1 = B*n then Value.pair (.bit false) (multiplicativeWeights_aux_store A)
  else Value.pair (.bit true) (.rats (multiplicativeWeights_aux_y D B A))

private theorem multiplicativeWeights_aux_correct (P : ℕ) (hw : 0 ≤ w) (ha : 0 < a) (hp : 1 ≤ P) :
    WeightsReply D w a P (multiplicativeWeights_aux_result D (4*P) (multiplicativeWeights_aux_history g D w a (4*P) (4*P*n))) := by
  let b := 4*P
  let A := multiplicativeWeights_aux_history g D w a b (b*n)
  have hb : 0 < b := by unfold b; omega
  obtain ⟨⟨C,hC⟩,_,full,bd⟩ := multiplicativeWeights_aux_invariantMW g D w a b hw ha hb (b*n)
  change ∀ i, (C i).arcs = A.2 i ∧ _ at hC
  change WeightsReply D w a P (multiplicativeWeights_aux_result D b A)
  by_cases h : A.1 = b*n
  · have cheap : CheapCycles D w a C := by
      refine ⟨fun i ↦ (hC i).2,fun v ↦ ?_⟩
      have eq : (univ.filter fun i ↦ v ∈ (C i).verts).card = multiplicativeWeights_aux_occ D A v := by
        unfold multiplicativeWeights_aux_occ
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro i _
        simp [SimpleCycle.verts,(hC i).1]
      rw [eq]
      have le : multiplicativeWeights_aux_u D A v ≤ multiplicativeWeights_aux_total D A :=
        single_le_sum (f := multiplicativeWeights_aux_u D A) (fun j _ ↦ (multiplicativeWeights_aux_pos D A j).le) (mem_univ v)
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
        ((le.trans bd).trans_lt (multiplicativeWeights_aux_exp b n hb))
    have out : multiplicativeWeights_aux_store A = .vec A.1 fun i ↦ .ofList (fun j ↦ .idx j.val) (C i).arcs := by
      apply congrArg (Value.vec _)
      funext i
      rw [(hC i).1]
      rfl
    right
    rw [multiplicativeWeights_aux_result,ite_eq_left h]
    change ∃ C' : Fin (b*n) → SimpleCycle D, _ ∧ _
    rw [← h]
    exact ⟨C,congrArg (Value.pair (.bit false)) out,cheap⟩
  have nn : 0 ≤ multiplicativeWeights_aux_len D w a b A :=
    fun e ↦ add_nonneg (div_nonneg (hw e) ha.le) ((multiplicativeWeights_aux_budget D b A).1 _)
  exact .inl ⟨multiplicativeWeights_aux_y D b A,ite_eq_right h,multiplicativeWeights_aux_budget D b A,
    multiplicativeWeights_aux_charged g D _ nn (full.resolve_left h)⟩

end

section

open GroupSFM GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {N M K B : Ω → ℕ} {G : Ω → Type}
  [∀ i, AddCommGroup (G i)] {g : ∀ i, Fin (K i) ≃ G i}
  {D : ∀ i, NetworkOpt.Digraph (G i) (N i) (M i)} {w : ∀ i, Fin (M i) → ℚ}
  {A : ∀ i, multiplicativeWeights_aux_History (M i)} {a : Ω → ℚ}
  (hn : SP E (fun i ↦ .idx (N i)))
  (ht : SP E (fun i ↦ .indices fun e ↦ ((D i).tail e).val))
  (hh : SP E (fun i ↦ .indices fun e ↦ ((D i).head e).val))
  (hg : SP E (fun i ↦ .group (g i)))
  (hl : SP E (fun i ↦ .labels (g i) (D i).gain))
  (hw : SP E (fun i ↦ .rats (w i)))
  (ha : SP E (fun i ↦ .rat (a i)))
  (hb : SP E (fun i ↦ .idx (B i)))
  (hs : SP E (fun i ↦ multiplicativeWeights_aux_store (A i)))

omit [∀ i, AddCommGroup (G i)] in
include hn ht hs in
theorem multiplicativeWeights_aux_yReg (hr : SP E (fun i ↦ .rat (B i))) : SP E (fun i ↦ .rats (multiplicativeWeights_aux_y (D i) (B i) (A i))) := by
  have u : SP E (fun i ↦ .rats (multiplicativeWeights_aux_u (D i) (A i))) := by
    refine hn.vector fun F l v ↦ ?_
    have mask : SP F (fun i ↦ .mask (univ.filter fun j ↦
        i.2 ∈ ((A i.1).2 j).map (D i.1).tail)) := by
      refine (hs.len.pull l).mask fun _ r j ↦ ?_
      have p := ((hs.pull (r.trans l)).get j).pathMap (ht.pull (r.trans l))
      exact (p.pathMem (v.pull r)).iff fun _ ↦ by simp
    exact ((Run.const F 2).castQ.powQ mask.card).congr fun i ↦ by simp [multiplicativeWeights_aux_u,multiplicativeWeights_aux_occ]
  refine hn.vector fun _ l v ↦ ?_
  exact ((hr.pull l).mulQ ((u.pull l).entry v)).divQ (u.sumQArray.pull l)
    (fun i ↦ (multiplicativeWeights_aux_positive (D i.1) (A i.1) i.2).ne')

omit [∀ i, AddCommGroup (G i)] in
include hn ht hb hs in
private theorem multiplicativeWeights_aux_yCode : SP E (fun i ↦ .rats (multiplicativeWeights_aux_y (D i) (B i) (A i))) :=
  multiplicativeWeights_aux_yReg hn ht hs hb.castQ

omit [∀ i, AddCommGroup (G i)] in
include hn ht hh hw ha hb hs in
private theorem multiplicativeWeights_aux_lenCode (pos : ∀ i, 0 < a i) :
    SP E (fun i ↦ .rats (multiplicativeWeights_aux_len (D i) (w i) (a i) (B i) (A i))) := by
  have y := multiplicativeWeights_aux_yCode hn ht hb hs
  refine hw.len.vector fun _ l e ↦ ?_
  exact (((hw.pull l).entry e).divQ (ha.pull l) (fun i ↦ (pos i.1).ne')).addQ
    ((y.pull l).entry ((hh.pull l).get e))

include hs in
theorem multiplicativeWeights_aux_pushCode {p : ∀ i, List (Fin (M i))}
    (hp : SP E (fun i ↦ .pathIds (p i))) :
    SP E (fun i ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_push (A i) (p i))) := by
  refine (hs.prepend hp).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.cases <;> simp [multiplicativeWeights_aux_push]

include hn ht hh hg hl hw ha hb hs in
private theorem multiplicativeWeights_aux_updateCode (pos : ∀ i, 0 < a i) :
    SP E (fun i ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_update (g i) (D i) (w i) (a i) (B i) (A i))) := by
  let cost := fun i ↦ multiplicativeWeights_aux_len (D i) (w i) (a i) (B i) (A i)
  let R := fun i ↦ multiplicativeWeights_aux_bad (g i) (D i) (cost i)
  have c := multiplicativeWeights_aux_lenCode hn ht hh hw ha hb hs pos
  refine (multiplicativeWeights_aux_roundCode hn ht hh hg hl c).share fun _ d t _ ↦ ?_
  have dim := (hn.mul hg.snd.len).pull d
  have ht := ht.pull d
  have hg := hg.pull d
  have hl := hl.pull d
  have hs := hs.pull d
  have c := c.pull d
  have test := dim.any (R := R) fun _ l j ↦
    multiplicativeWeights_aux_badCode (hg.pull l) (c.pull l) (t.pull l) j
  refine test.branchOn ?_ ?_
  · intro F r
    have hi := (dim.pull r).selectIndex (R := fun i ↦ R i.val) (fun i ↦ i.property)
      fun _ l j ↦ multiplicativeWeights_aux_badCode (hg.pull (l.trans r)) (c.pull (l.trans r))
        (t.pull (l.trans r)) j
    have p := multiplicativeWeights_aux_cycleCode (ht.pull r) (hg.pull r) (hl.pull r) (t.pull r) hi
    exact (multiplicativeWeights_aux_pushCode (hs.pull r) p).congr fun i ↦ by rw [multiplicativeWeights_aux_update,dite_eq_left i.property]; rfl
  intro F r
  exact (hs.pull r).congr fun i ↦ by rw [multiplicativeWeights_aux_update,dite_eq_right i.property]; rfl

include hn ht hh hg hl hw ha hb in
private theorem multiplicativeWeights_aux_historyCode (pos : ∀ i, 0 < a i) (nn : ∀ i, 0 ≤ w i) (big : ∀ i, 0 < B i) :
    SP E (fun i ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_history (g i) (D i) (w i) (a i) (B i) (B i * N i))) := by
  let S := fun i ↦ multiplicativeWeights_aux_history (g i) (D i) (w i) (a i) (B i)
  have count := hb.mul hn
  refine count.fold (s := fun i r ↦ multiplicativeWeights_aux_store (S i r)) ?_ ⟨?_,?_⟩ ?_
  · exact (Run.nil E fun i (p : List (Fin (M i))) ↦ .pathIds p).congr fun i ↦ by
      apply congrArg (Value.vec 0); exact funext fun j ↦ Fin.elim0 j
  · let I := Steps (fun i ↦ B i * N i)
    let L := fun i : I ↦ S i.1 i.2.val
    have t : Time (fun i : I ↦ E.N i.1) (fun i ↦ (L i).1) :=
      (count.idx_time.pull Sigma.fst).mono fun i ↦
        ((multiplicativeWeights_aux_invariantMW (g i.1) (D i.1) (w i.1) (a i.1) (B i.1)
          (nn i.1) (pos i.1) (big i.1) i.2.val).2.1).trans i.2.isLt.le
    have b := (((hn.idx_time.mul ht.len.idx_time).add hn.idx_time).add (.const 1)).pull
      (fun i : I ↦ i.1)
    refine WordCost.vec t ((b.pull Sigma.fst).mono fun i ↦ ?_)
    obtain ⟨C,hC⟩ := (multiplicativeWeights_aux_invariantMW (g i.1.1) (D i.1.1) (w i.1.1) (a i.1.1) (B i.1.1)
      (nn i.1.1) (pos i.1.1) (big i.1.1) i.1.2.val).1
    have len : ((L i.1).2 i.2).length ≤ N i.1.1 := by
      have h := (C i.2).nodupVerts.length_le_card
      simpa [(hC i.2).1,L,S] using h
    refine (Value.list_words (w := M i.1.1) (fun j _ ↦ j.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _
  · exact (Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ Value.list_width fun _ _ ↦ le_rfl
  intro F l j z
  exact (multiplicativeWeights_aux_updateCode (hn.pull l) (ht.pull l) (hh.pull l) (hg.pull l) (hl.pull l)
    (hw.pull l) (ha.pull l) (hb.pull l) z (fun i ↦ pos i.1)).congr fun i ↦ by
      simp only [S,multiplicativeWeights_aux_history,Function.iterate_succ_apply']

include hn ht hh hg hl hw ha hb in
private theorem multiplicativeWeights_aux_resultCode (pos : ∀ i, 0 < a i) (nn : ∀ i, 0 ≤ w i) (big : ∀ i, 0 < B i) :
    SP E (fun i ↦ multiplicativeWeights_aux_result (D i) (B i)
      (multiplicativeWeights_aux_history (g i) (D i) (w i) (a i) (B i) (B i * N i))) := by
  refine (multiplicativeWeights_aux_historyCode hn ht hh hg hl hw ha hb pos nn big).share fun F d t _ ↦ ?_
  exact (t.len.eq ((hb.mul hn).pull d)).ite ((Run.no F).both t)
    ((Run.yes F).both (multiplicativeWeights_aux_yCode (hn.pull d) (ht.pull d) (hb.pull d) t))

end

section

open GroupSFM GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates
  TrimodularIP.Program

structure multiplicativeWeights_aux_Input where
  n : ℕ
  m : ℕ
  k : ℕ
  P : ℕ
  G : Type
  add : AddCommGroup G
  group : Fin k ≃ G
  graph : NetworkOpt.PricedGraph G n m
  a : IP.Fractions 1
  big : 1 ≤ P
  cost : 0 ≤ graph.price.val
  pos : 0 < a.val 0

attribute [local instance] multiplicativeWeights_aux_Input.add

def multiplicativeWeights_aux_size (i : multiplicativeWeights_aux_Input) := i.n + i.m + i.k + i.P

def multiplicativeWeights_aux_src (i : multiplicativeWeights_aux_Input) :=
  start (.pair (.idx i.P) (.pair (.pricedGraph i.group i.graph) (.fractions i.a)))

def multiplicativeWeights_aux_accept (i : multiplicativeWeights_aux_Input) :=
  WeightsReply i.graph.D i.graph.price.val (i.a.val 0) i.P

private def multiplicativeWeights_aux_out (i : multiplicativeWeights_aux_Input) :=
  multiplicativeWeights_aux_result i.graph.D (4*i.P) (multiplicativeWeights_aux_history i.group i.graph.D i.graph.price.val
    (i.a.val 0) (4*i.P) (4*i.P*i.n))

theorem multiplicativeWeights_aux_words : Time multiplicativeWeights_aux_size (fun i ↦ (multiplicativeWeights_aux_src i).words) := by
  have hn : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.n := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  have hm : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.m := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  have hk : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.k := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  have hp : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.P := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  exact WordCost.pair (.const 4) (WordCost.pair (hp.add (.const 1)) (WordCost.pair
    (roundingCycles_aux_Bounds.roundingCycles_aux_graph hn hm hk)
    (WordCost.fractions (.const 1))))

private theorem multiplicativeWeights_aux_act {E : Env multiplicativeWeights_aux_Input} (arg : Act E multiplicativeWeights_aux_src) :
    Act E multiplicativeWeights_aux_out := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  refine mapAct seed arg.snd fun F x ↦ ?_
  have t := x.snd.fst
  have group := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_table t.snd.snd.snd.fst
  have a := x.snd.snd.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero F)
  exact multiplicativeWeights_aux_resultCode t.fst t.snd.fst.fst t.snd.fst.snd group t.snd.snd.snd.snd
    t.snd.snd.fst.fractionValues a ((Run.const F 4).mul x.fst) (fun i ↦ i.pos)
      (fun i ↦ i.cost) (fun i ↦ Nat.mul_pos (by decide) i.big)

theorem multiplicativeWeights_aux_runs :
    ∃ (q : ICode) (d e : ℕ), ∀ i, Runs q d e (multiplicativeWeights_aux_size i) (multiplicativeWeights_aux_src i) (multiplicativeWeights_aux_accept i) := by
  let E := make multiplicativeWeights_aux_size multiplicativeWeights_aux_src multiplicativeWeights_aux_words
  have arg : Act E multiplicativeWeights_aux_src := Act.arg _ rfl
  exact Act.finish (N := multiplicativeWeights_aux_size) (src := multiplicativeWeights_aux_src) (h := multiplicativeWeights_aux_words)
    (accept := multiplicativeWeights_aux_accept) (multiplicativeWeights_aux_act arg) fun i ↦
      multiplicativeWeights_aux_correct i.group i.graph.D i.graph.price.val (i.a.val 0) i.P i.cost i.pos i.big

end
end GroupOptimization.DeltaModularIP
end

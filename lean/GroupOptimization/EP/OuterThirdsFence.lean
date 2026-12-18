module

public import GroupOptimization.Statements.OuterReturns
import GroupOptimization.Digraph.Menger
import GroupOptimization.EP.WellLinkedFence
import all GroupOptimization.EP.WellLinkedFence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup

/-! # Turned columns and well-linked endpoints in an arbitrary fence

Each new column descends in the middle third and then turns right to the next
column. Its two endpoints have different vertical routes to the transfer rows.
-/

namespace GroupOptimization.OuterReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.OrderedReturns
open GroupOptimization.LinkedFence (pos lookup pos_get pos_inj slice_exact start_mem finish_mem ordered_pos
  infix_between prior_of_sub unique_row start_pos finish_pos sub_pos)
open scoped Classical

universe u
variable {V : Type u} {D : Digraph V} {a c p q r m : ℕ}

/-- The inclusive segment of a simple path from one specified vertex to another. -/
private theorem slice [DecidableEq V] (P : DirPath D) {x y : V}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (h : pos P x ≤ pos P y) :
    ∃ I : DirPath D, I.IsSubpath P ∧ I.start = x ∧ I.finish = y ∧
      ∀ z, z ∈ I.verts ↔ z ∈ P.verts ∧ pos P x ≤ pos P z ∧ pos P z ≤ pos P y := by
  obtain ⟨I,sub,hs,ht,mem⟩ := slice_exact P
    ⟨_,List.idxOf_lt_length_of_mem hx⟩ ⟨_,List.idxOf_lt_length_of_mem hy⟩ h
  exact ⟨I,sub,hs.trans (lookup hx),ht.trans (lookup hy),mem⟩

private theorem col_lt [DecidableEq V] (F : AlternatingFence D a c)
    {i k : Fin a} {j : Fin c} (h : i < k) {x y : V}
    (hx : x ∈ (F.contact i j).verts) (hy : y ∈ (F.contact k j).verts) :
    pos (F.cols.paths j) x < pos (F.cols.paths j) y :=
  ordered_pos (F.colOrder j i k h) ((F.onCol i j).sublist.subset hx)
    ((F.onCol k j).sublist.subset hy) hx hy

private theorem row_lt [DecidableEq V] (F : AlternatingFence D a c)
    {i : Fin a} (even : i.val % 2 = 0) {j k : Fin c} (h : j < k) {x y : V}
    (hx : x ∈ (F.contact i j).verts) (hy : y ∈ (F.contact i k).verts) :
    pos (F.rows.paths i) x < pos (F.rows.paths i) y := by
  have ord := F.rowOrder i j k h
  rw [ite_eq_left even] at ord
  exact ordered_pos ord ((F.onRow ..).sublist.subset hx) ((F.onRow ..).sublist.subset hy) hx hy

/-- A simple concatenation at the only common vertex. -/
private theorem join_paths (P Q : DirPath D) (eq : P.finish = Q.start)
    (overlap : ∀ x ∈ P.verts, x ∈ Q.verts → x = Q.start) :
    ∃ C : DirPath D, C.start = P.start ∧ C.finish = Q.finish ∧ P.IsSubpath C ∧
      ∀ x ∈ C.verts, x ∈ P.verts ∨ x ∈ Q.verts := by
  have nd : (Q.start :: Q.verts.tail).Nodup := List.cons_head_tail Q.nonempty ▸ Q.nodup
  let J := LinkedFence.join P.toDirWalk Q.toDirWalk eq
  have simple : J.verts.Nodup := List.nodup_append'.mpr ⟨P.nodup,(List.nodup_cons.mp nd).2,
    fun _ hx hy ↦ (List.nodup_cons.mp nd).1 (overlap _ hx (List.mem_of_mem_tail hy) ▸ hy)⟩
  refine ⟨⟨J,simple⟩,LinkedFence.join_start eq,LinkedFence.join_finish eq,?_,?_⟩
  · exact (List.prefix_append P.verts Q.verts.tail).isInfix
  · intro x hx
    exact (List.mem_append.mp hx).imp_right List.mem_of_mem_tail

/-- The endpoints lie on distinct original columns in the middle third, and on
rows between the two given levels, inclusive. -/
private def Accessible (F : AlternatingFence D a c) (A : Finset V) (top bot : Fin a) : Prop :=
  ∃ col : A ↪ Fin c, ∀ x, c/3 ≤ (col x).val ∧ (col x).val < c-c/3 ∧
    ∃ i, top ≤ i ∧ i ≤ bot ∧ x.val = (F.contact i (col x)).start

private theorem accessible_of_cover (F : AlternatingFence D a c) {A : Finset V} {ι : Type*}
    {top bot : Fin a} (col : ι ↪ Fin c) (row : ι → Fin a)
    (middle : ∀ k, c/3 ≤ (col k).val ∧ (col k).val < c-c/3)
    (band : ∀ k, top ≤ row k ∧ row k ≤ bot)
    (cover : ∀ x : A, ∃ k, x.val = (F.contact (row k) (col k)).start) :
    Accessible F A top bot := by
  choose k hk using cover
  have inj : Function.Injective k := fun x y eq ↦ Subtype.ext ((hk x).trans (eq ▸ (hk y).symm))
  exact ⟨⟨fun x ↦ col (k x),col.injective.comp inj⟩,fun x ↦
    ⟨(middle _).1,(middle _).2,row _,(band _).1,(band _).2,hk x⟩⟩

/-- One turned column and the exact interval supporting its horizontal part. -/
private structure Turn [DecidableEq V] (F : AlternatingFence D a c) (top bot : Fin a)
    (left right : Fin c) where
  path : DirPath D
  stem : DirPath D
  stemCol : stem.IsSubpath (F.cols.paths left)
  stemPath : stem.IsSubpath path
  first : path.start = (F.contact top left).start
  last : path.finish = (F.contact bot right).start
  inside : ∀ i, top < i → i < bot → (F.contact i left).IsSubpath stem
  support : ∀ x ∈ path.verts, x ∈ stem.verts ∨
    (x ∈ (F.rows.paths bot).verts ∧
      pos (F.rows.paths bot) (F.contact bot left).finish ≤ pos (F.rows.paths bot) x ∧
      pos (F.rows.paths bot) x ≤ pos (F.rows.paths bot) (F.contact bot right).start)

private theorem turn_exists [DecidableEq V] (F : AlternatingFence D a c) {top bot : Fin a}
    {left right : Fin c} (tb : top < bot) (even : bot.val % 2 = 0) (lr : left < right) :
    Nonempty (Turn F top bot left right) := by
  let I := F.contact bot left
  have joinCol := (F.onCol bot left).sublist.subset (finish_mem I)
  have joinRow := (F.onRow bot left).sublist.subset (finish_mem I)
  obtain ⟨P,pcol,ps,pt,pm⟩ := slice _ ((F.onCol top left).sublist.subset (start_mem _))
    joinCol (col_lt F tb (start_mem _) (finish_mem I)).le
  obtain ⟨Q,qrow,qs,qt,qm⟩ := slice _ joinRow ((F.onRow bot right).sublist.subset (start_mem _))
    (row_lt F even lr (finish_mem I) (start_mem _)).le
  obtain ⟨C,cs,ct,pc,mem⟩ := join_paths P Q (pt.trans qs.symm) (by
    intro x hp hq
    have hrow := qrow.sublist.subset hq
    have hi : x ∈ I.verts := F.allCommon bot left x hrow (pcol.sublist.subset hp)
    have upper : pos I x ≤ pos I I.finish := by
      rw [finish_pos]
      have := List.idxOf_lt_length_of_mem hi
      unfold pos
      omega
    have le := (sub_pos (F.onRow bot left) hi (finish_mem I)).mp upper
    exact (pos_inj hrow joinRow (le.antisymm ((qm x).mp hq).2.1)).trans qs.symm)
  refine ⟨⟨C,P,pcol,pc,cs.trans ps,ct.trans qt,?_,?_⟩⟩
  · intro i ht hb
    have keep {x} (hx : x ∈ (F.contact i left).verts) : x ∈ P.verts :=
      (pm x).mpr ⟨(F.onCol ..).sublist.subset hx,
        (col_lt F ht (start_mem _) hx).le,(col_lt F hb hx (finish_mem I)).le⟩
    exact infix_between (F.onCol ..) pcol (keep (start_mem _)) (keep (finish_mem _))
  · intro x hx
    exact (mem x hx).imp_right (qm x).mp

private theorem turns_disjoint [DecidableEq V] {F : AlternatingFence D a c}
    {top bot : Fin a} {j j' k k' : Fin c} (even : bot.val % 2 = 0)
    (left : j < j') (gap : j' < k) (P : Turn F top bot j j') (Q : Turn F top bot k k') :
    P.path.verts.Disjoint Q.path.verts := by
  intro x hP hQ
  rcases P.support x hP with hs | ⟨hr,_,he⟩
  · have hc := P.stemCol.sublist.subset hs
    rcases Q.support x hQ with hs' | ⟨hr',hb',_⟩
    · exact F.cols.disjoint (left.trans gap).ne hc (Q.stemCol.sublist.subset hs')
    · have before := row_lt F even (left.trans gap) (F.allCommon bot j x hr' hc) (finish_mem _)
      exact (not_lt_of_ge hb') before
  · rcases Q.support x hQ with hs' | ⟨_,hb',_⟩
    · have after := row_lt F even gap (start_mem _) (F.allCommon bot k x hr (Q.stemCol.sublist.subset hs'))
      exact (not_lt_of_ge he) after
    · have before := row_lt F even gap (start_mem _) (finish_mem _)
      exact (not_lt_of_ge (hb'.trans he)) before

private theorem prior_in_path [DecidableEq V] {P Q I J : DirPath D}
    (sub : Q.IsSubpath P) (hI : I.IsSubpath Q) (hJ : J.IsSubpath Q) (ord : PrecedesOn Q I J) :
    PrecedesOn P I J := by
  intro i j hi hj
  have hx := hI.sublist.subset hi
  have hy := hJ.sublist.subset hj
  have lt := ordered_pos ord hx hy hi hj
  obtain ⟨d,offset,_⟩ := LinkedFence.infix_offset sub
  have cmp := Nat.add_lt_add_left lt d
  rw [← offset _ hx,← offset _ hy,pos_get,pos_get] at cmp
  exact cmp

/-- There are m right-going rows above the new fence and another m below it.
The endpoint on each member of a column pair lies in that protected band. -/
private structure Buffered (F : AlternatingFence D a c) (A : Finset V) (m : ℕ) : Prop where
  ports : ∃ top bot : Fin a, Accessible F A top bot ∧
    (∃ above : Fin m ↪ Fin a, ∀ j, above j < top ∧ (above j).val % 2 = 0) ∧
    (∃ below : Fin m ↪ Fin a, ∀ j, bot < below j ∧ (below j).val % 2 = 0)

private theorem subfence [DecidableEq V] (F : AlternatingFence D (6*p) c)
    (positive : 1 ≤ q) (size : m = 12*q) (rowsEnough : m ≤ p) (colsEnough : m ≤ c/3) :
    ∃ E : AlternatingFence D (6*q) (3*q), Buffered F (E.cols.starts ∪ E.cols.ends) m ∧
      ∀ x, E.UsesVertex x → F.UsesVertex x := by
  let left (j : Fin (3*q)) : Fin c := ⟨c/3+2*j.val,by have := j.isLt; omega⟩
  let right (j : Fin (3*q)) : Fin c := ⟨c/3+2*j.val+1,by have := j.isLt; omega⟩
  let top : Fin (6*p) := ⟨2*m,by omega⟩
  let bot : Fin (6*p) := ⟨2*m+2+6*q,by omega⟩
  let row : Fin (6*q) ↪ Fin (6*p) := ⟨fun i ↦ ⟨2*m+2+i.val,by have := i.isLt; omega⟩,
    fun i j h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have tb : top < bot := by change 2*m < 2*m+2+6*q; omega
  have even : bot.val % 2 = 0 := by change (2*m+2+6*q)%2=0; omega
  have before (i : Fin (6*q)) : top < row i := by change 2*m < 2*m+2+i.val; omega
  have after (i : Fin (6*q)) : row i < bot := by change 2*m+2+i.val < 2*m+2+6*q; omega
  have lr (j) : left j < right j := by change c/3+2*j.val < c/3+2*j.val+1; omega
  have gap {j k : Fin (3*q)} (h : j < k) : right j < left k := by
    change c/3+2*j.val+1 < c/3+2*k.val
    have : j.val < k.val := h
    omega
  let turns (j) := (turn_exists F tb even (lr j)).some
  let rows : Linkage D (6*q) := ⟨fun i ↦ F.rows.paths (row i),
    fun _ _ h ↦ F.rows.disjoint (row.injective.ne h)⟩
  let cols : Linkage D (3*q) := ⟨fun j ↦ (turns j).path,by
    intro j k ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact turns_disjoint even (lr j) (gap h) _ _
    · exact (turns_disjoint even (lr k) (gap h) (turns k) (turns j)).symm⟩
  have inc (i j) := (turns j).inside (row i) (before i) (after i)
  let E : AlternatingFence D (6*q) (3*q) := {
    rows, cols
    contact i j := F.contact (row i) (left j)
    onRow i j := F.onRow _ _
    onCol i j := (inc i j).trans (turns j).stemPath
    allCommon i j x hx hy := by
      rcases (turns j).support x hy with hv | ⟨hr,_,_⟩
      · exact F.allCommon _ _ x hx ((turns j).stemCol.sublist.subset hv)
      · exact False.elim (F.rows.disjoint (after i).ne hx hr)
    colOrder j i k h := prior_in_path (turns j).stemPath (inc i j) (inc k j)
      (prior_of_sub (turns j).stemCol (F.colOrder _ _ _ (Nat.add_lt_add_left h (2*m+2))))
    rowOrder i j k h := by
      have ord := F.rowOrder (row i) (left j) (left k) ((lr j).trans (gap h))
      have parity : (row i).val % 2 = i.val % 2 := by change (2*m+2+i.val)%2 = _; omega
      rwa [parity] at ord
    disjointEnds j k eq := by
      have e := (turns j).first.symm.trans (eq.trans (turns k).last)
      have htop := (F.onRow top (left j)).sublist.subset (start_mem _)
      have hbot := (F.onRow bot (right k)).sublist.subset (start_mem _)
      exact F.rows.disjoint tb.ne htop (e ▸ hbot) }
  refine ⟨E,⟨top,bot,?_,?_,?_⟩,?_⟩
  · let col (v : Fin (3*q) ⊕ Fin (3*q)) := v.elim left right
    have inj : Function.Injective col := by
      rintro (i|i) (j|j) h <;> have eq := congrArg Fin.val h <;>
        simp only [col,Sum.elim_inl,Sum.elim_inr,left,right] at eq
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    apply accessible_of_cover F ⟨col,inj⟩ (Sum.elim (fun _ ↦ top) (fun _ ↦ bot))
    · rintro (j|j) <;> have := j.isLt <;> dsimp [col,left,right] <;> omega
    · rintro (j|j)
      · exact ⟨le_rfl,tb.le⟩
      · exact ⟨tb.le,le_rfl⟩
    · intro x
      rcases Finset.mem_union.mp x.property with h | h
      · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
        exact ⟨.inl j,eq.symm.trans (turns j).first⟩
      · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
        exact ⟨.inr j,eq.symm.trans (turns j).last⟩
  · refine ⟨⟨fun j ↦ ⟨2*j.val,by have := j.isLt; omega⟩,?_⟩,?_⟩
    · intro i j e
      have h : 2*i.val=2*j.val := congrArg Fin.val e
      exact Fin.ext (by omega)
    · intro j
      change 2*j.val < 2*m ∧ (2*j.val)%2=0
      have := j.isLt
      omega
  · refine ⟨⟨fun j ↦ ⟨bot.val+2+2*j.val,by dsimp [bot]; have := j.isLt; omega⟩,?_⟩,?_⟩
    · intro i j e
      have h : bot.val+2+2*i.val=bot.val+2+2*j.val := congrArg Fin.val e
      exact Fin.ext (by omega)
    · intro j
      change bot.val < bot.val+2+2*j.val ∧ (bot.val+2+2*j.val)%2=0
      omega
  · rintro x (⟨i,hx⟩ | ⟨j,hx⟩)
    · exact Or.inl ⟨row i,hx⟩
    · rcases (turns j).support x hx with hv | ⟨hr,_,_⟩
      · exact Or.inr ⟨left j,(turns j).stemCol.sublist.subset hv⟩
      · exact Or.inl ⟨bot,hr⟩

/-- The columns designated at each end of the return linkage are distinct. -/
private theorem endpoints (F : AlternatingFence D a c) (R : Linkage D r) (ends : OuterThirdReturns F R) :
    ∃ b t : Fin r ↪ Fin c, ∀ i,
      (c-c/3 ≤ (b i).val ∧ (R.paths i).start = (F.cols.paths (b i)).finish) ∧
      ((t i).val < c/3 ∧ (R.paths i).finish = (F.cols.paths (t i)).start) := by
  choose b hb using fun i ↦ (ends i).1
  choose t ht using fun i ↦ (ends i).2
  have ib : Function.Injective b := by
    intro i j h
    have eq := (hb i).2.trans (h ▸ (hb j).2.symm)
    exact unique_row R (start_mem _) (eq ▸ start_mem (R.paths j))
  have it : Function.Injective t := by
    intro i j h
    have eq := (ht i).2.trans (h ▸ (ht j).2.symm)
    exact unique_row R (finish_mem _) (eq ▸ finish_mem (R.paths j))
  exact ⟨⟨b,ib⟩,⟨t,it⟩,fun i ↦ ⟨hb i,ht i⟩⟩

private theorem width (F : AlternatingFence D a c) (R : Linkage D r) (ends : OuterThirdReturns F R) :
    r ≤ c/3 := by
  obtain ⟨_,t,h⟩ := endpoints F R ends
  let e (i : Fin r) : Fin (c/3) := ⟨(t i).val,(h i).2.1⟩
  have inj : Function.Injective e := fun _ _ eq ↦ t.injective (Fin.ext (congrArg (fun j : Fin (c/3) ↦ j.val) eq))
  simpa using Fintype.card_le_of_injective e inj

private theorem survivor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Finset V) (hit : V → Finset ι) (d : ℕ) (count : ∀ v ∈ X, (hit v).card ≤ d)
    (bound : X.card*d < Fintype.card ι) : ∃ i, ∀ v ∈ X, i ∉ hit v := by
  have h := Finset.card_biUnion_le_card_mul X hit d count
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (X.biUnion hit).card < (Finset.univ : Finset ι).card by simpa using h.trans_lt bound)
  exact ⟨i,fun v hv h ↦ hi (Finset.mem_biUnion.mpr ⟨v,hv,h⟩)⟩

private def users {ι : Type*} [Fintype ι] [DecidableEq V] {r : ℕ}
    (L : Linkage D r) (f : ι ↪ Fin r) (v : V) :=
  Finset.univ.filter fun i ↦ v ∈ (L.paths (f i)).verts

private theorem count_users {ι : Type*} [Fintype ι] [DecidableEq V] {r : ℕ}
    (L : Linkage D r) (f : ι ↪ Fin r) (v : V) : (users L f v).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  exact f.injective (unique_row L (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

private theorem clean_member [DecidableEq V] {ι : Type*} [Fintype ι] (L : Linkage D r)
    (f : ι ↪ Fin r) (X : Finset V) (bound : X.card < Fintype.card ι) :
    ∃ i, (L.paths (f i)).toDirWalk.Avoids X := by
  classical
  obtain ⟨i,clean⟩ := survivor X (users L f) 1 (fun v _ ↦ count_users ..) (by simpa using bound)
  exact ⟨i,fun v hv h ↦ clean v h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)⟩

private theorem clean_terminal [DecidableEq V] {F : AlternatingFence D a c} {top bot : Fin a}
    {A S X : Finset V} (acc : Accessible F A top bot) (sub : S ⊆ A) (bound : X.card < S.card) :
    ∃ x ∈ S, ∃ j : Fin c, c/3 ≤ j.val ∧ j.val < c-c/3 ∧ (F.cols.paths j).toDirWalk.Avoids X ∧
      ∃ i : Fin a, top ≤ i ∧ i ≤ bot ∧ x = (F.contact i j).start := by
  obtain ⟨col,port⟩ := acc
  let incl : S ↪ A := ⟨fun x ↦ ⟨x.val,sub x.property⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun y : A ↦ y.val) h)⟩
  obtain ⟨x,hx⟩ := clean_member F.cols (incl.trans col) X (by simpa using bound)
  obtain ⟨lo,hi,i,hi₁,hi₂,eq⟩ := port (incl x)
  exact ⟨x.val,x.property,col (incl x),lo,hi,hx,i,hi₁,hi₂,eq⟩

/-- A vertex can spoil one return and one of all the terminal columns. -/
private theorem clean_return [DecidableEq V] (F : AlternatingFence D a c) (R : Linkage D r)
    (b t : Fin r ↪ Fin c) (apart : ∀ i j, b i ≠ t j) (X : Finset V) (bound : X.card*2 < r) :
    ∃ i, (R.paths i).toDirWalk.Avoids X ∧ (F.cols.paths (b i)).toDirWalk.Avoids X ∧
      (F.cols.paths (t i)).toDirWalk.Avoids X := by
  let wr := users R (Function.Embedding.refl _)
  let wb := users F.cols b
  let wt := users F.cols t
  have one (v : V) : (wb v ∪ wt v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact b.injective (unique_row F.cols (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    · exact False.elim (apart i j (unique_row F.cols (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
    · exact False.elim (apart j i (unique_row F.cols (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2))
    · exact t.injective (unique_row F.cols (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  obtain ⟨i,clean⟩ := survivor X (fun v ↦ wr v ∪ (wb v ∪ wt v)) 2 (by
    intro v _
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (count_users ..) (one v)))
    (by simpa using bound)
  refine ⟨i,?_,?_,?_⟩ <;> intro v hv h <;> apply clean v h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))

private theorem walk_segment [DecidableEq V] (P : DirPath D) {x y : V} {X : Finset V}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (h : pos P x ≤ pos P y)
    (clean : P.toDirWalk.Avoids X) : WalkAvoiding D x y X := by
  obtain ⟨Q,sub,hs,ht,_⟩ := slice P hx hy h
  exact ⟨Q.toDirWalk,hs,ht,fun z hz ↦ clean z (sub.sublist.subset hz)⟩

private theorem walk_trans {x y z : V} {X : Finset V}
    (p : WalkAvoiding D x y X) (q : WalkAvoiding D y z X) : WalkAvoiding D x z X := by
  obtain ⟨P,hx,hy,hP⟩ := p
  obtain ⟨Q,hy',hz,hQ⟩ := q
  have e := hy.trans hy'.symm
  refine ⟨LinkedFence.join P Q e,(LinkedFence.join_start e).trans hx,(LinkedFence.join_finish e).trans hz,?_⟩
  intro v hv
  change v ∈ P.verts ++ Q.verts.tail at hv
  exact (List.mem_append.mp hv).elim (hP v) (fun h ↦ hQ v (List.mem_of_mem_tail h))

private theorem walk_right [DecidableEq V] (F : AlternatingFence D a c)
    {X : Finset V} {i : Fin a} (even : i.val % 2 = 0) {j k : Fin c} (lt : j < k)
    (clean : (F.rows.paths i).toDirWalk.Avoids X) :
    WalkAvoiding D (F.contact i j).start (F.contact i k).start X :=
  walk_segment _ ((F.onRow ..).sublist.subset (start_mem _)) ((F.onRow ..).sublist.subset (start_mem _))
    (row_lt F even lt (start_mem _) (start_mem _)).le clean

private theorem walk_down [DecidableEq V] (F : AlternatingFence D a c)
    {X : Finset V} {i k : Fin a} (lt : i < k) {j : Fin c} (clean : (F.cols.paths j).toDirWalk.Avoids X) :
    WalkAvoiding D (F.contact i j).start (F.contact k j).start X :=
  walk_segment _ ((F.onCol ..).sublist.subset (start_mem _)) ((F.onCol ..).sublist.subset (start_mem _))
    (col_lt F lt (start_mem _) (start_mem _)).le clean

private theorem linked [Fintype V] [DecidableEq V] (F : AlternatingFence D a c)
    (R : Linkage D r) (ends : OuterThirdReturns F R) {A : Finset V} (ports : Buffered F A m)
    (budget : 2*A.card ≤ m) (enough : m ≤ r) : WellLinked D A := by
  intro S T hS hT card
  apply Exists.elim ((setMenger D S T S.card).mpr ?_)
  · rintro U ⟨hs,ht⟩
    exact ⟨U,Finset.eq_of_subset_of_card_le hs (by simp),
      Finset.eq_of_subset_of_card_le ht (by simp [card])⟩
  intro X hx
  obtain ⟨top,bot,acc,⟨upper,upperSpec⟩,lower,lowerSpec⟩ := ports.ports
  obtain ⟨x,hxS,j,_,hj,cx,i,_,hi,rfl⟩ := clean_terminal acc hS hx
  obtain ⟨y,hyT,j',hj',_,cy,i',hi',_,rfl⟩ := clean_terminal acc hT (hx.trans_eq card)
  have small := Finset.card_le_card hS
  have smallRows : X.card < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  obtain ⟨s,cs⟩ := clean_member F.rows upper X smallRows
  obtain ⟨l,cl⟩ := clean_member F.rows lower X smallRows
  obtain ⟨b,t,pairs⟩ := endpoints F R ends
  have apart (v w) : b v ≠ t w := by
    intro eq
    have lo := (pairs v).1.1
    have hi := (pairs w).2.1
    rw [eq] at lo
    omega
  obtain ⟨z,cr,cb,ct⟩ := clean_return F R b t apart X (by omega)
  obtain ⟨⟨hb,hs⟩,⟨ht,hf⟩⟩ := pairs z
  have first := walk_down F (hi.trans_lt (lowerSpec l).1) cx
  have outRow := walk_right F (lowerSpec l).2 (show j < b z from hj.trans_le hb) cl
  have inRow := walk_right F (upperSpec s).2 (show t z < j' from ht.trans_le hj') cs
  have last := walk_down F ((upperSpec s).1.trans_le hi') cy
  have rightHit := (F.onCol (lower l) (b z)).sublist.subset (start_mem _)
  have leftHit := (F.onCol (upper s) (t z)).sublist.subset (start_mem _)
  have toReturn := walk_segment _ rightHit (finish_mem _) (by
    rw [finish_pos]
    have := List.idxOf_lt_length_of_mem rightHit
    unfold pos
    omega) cb
  have fromReturn := walk_segment _ (start_mem _) leftHit (by rw [start_pos]; exact Nat.zero_le _) ct
  have ret : WalkAvoiding D (F.cols.paths (b z)).finish (F.cols.paths (t z)).start X :=
    ⟨(R.paths z).toDirWalk,hs,hf,cr⟩
  exact ⟨_,hxS,_,hyT,walk_trans first (walk_trans outRow (walk_trans toReturn
    (walk_trans ret (walk_trans fromReturn (walk_trans inRow last)))))⟩

private theorem full_outer [DecidableEq V] (F : AlternatingFence D (6*q) (3*q))
    (R : Linkage D q) (full : FullReturn F R) : OuterThirdReturns F R := by
  intro i
  constructor
  · have h : (R.paths i).start ∈ R.starts := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [full.1] at h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    have lo := (Finset.mem_filter.mp hj).2
    exact ⟨j,by omega,eq.symm⟩
  · have h : (R.paths i).finish ∈ R.ends := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [full.2] at h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    have hi := (Finset.mem_filter.mp hj).2
    exact ⟨j,by omega,eq.symm⟩

/-- Arcs in this spanning graph are exactly the arcs of the prescribed host. -/
private abbrev unionGraph {r c : ℕ} (F : AlternatingFence D r c) (R : Linkage D m) :=
  F.arcGraph ⊔ R.arcGraph

private theorem in_original_union [DecidableEq V] {r c t : ℕ}
    (F : AlternatingFence D r c) (R : Linkage D m)
    (E : AlternatingFence (unionGraph F R) (6*q) (3*q)) (Q : Linkage (unionGraph F R) q)
    (sub : ∀ x, E.UsesVertex x → F.UsesVertex x) (full : FullReturn E Q)
    (minor : HasButterflyMinor (E.withReturns fun i ↦ (Q.paths i).toDirWalk) (CylindricalGrid t)) :
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid t) := by
  let used (x : V) := F.UsesVertex x ∨ R.UsesVertex x
  have support {x y : V} (edge : (unionGraph F R).Adj x y) : used x ∧ used y := by
    rcases edge with (h | h) | h
    · have v := LinkedFence.arc_members F.rows h
      exact ⟨Or.inl (Or.inl v.1),Or.inl (Or.inl v.2)⟩
    · have v := LinkedFence.arc_members F.cols h
      exact ⟨Or.inl (Or.inr v.1),Or.inl (Or.inr v.2)⟩
    · have v := LinkedFence.arc_members R h
      exact ⟨Or.inr v.1,Or.inr v.2⟩
  obtain ⟨b,a,ends⟩ := endpoints E Q (full_outer E Q full)
  have mem {x} (h : E.UsesVertex x ∨ Q.UsesVertex x) : used x := by
    rcases h with h | ⟨i,hi⟩
    · exact Or.inl (sub x h)
    · have ne : (Q.paths i).finish ≠ (Q.paths i).start := fun eq ↦ E.disjointEnds (a i) (b i)
        ((ends i).2.2.symm.trans (eq.trans (ends i).1.2))
      have len := LinkedFence.length_of_distinct _ (finish_mem _) (start_mem _) ne
      rcases LinkedFence.incident (Q.paths i).toDirWalk len hi with ⟨_,edge⟩ | ⟨_,edge⟩
      · exact (support edge).1
      · exact (support edge).2
  let f : {x // E.UsesVertex x ∨ Q.UsesVertex x} ↪ {x // used x} :=
    ⟨fun x ↦ ⟨x.val,mem x.property⟩,fun _ _ h ↦ Subtype.ext (congrArg (fun x : {v // used v} ↦ x.val) h)⟩
  apply LinkedFence.minor_embed f _ minor
  rintro x y ((⟨i,h⟩ | ⟨i,h⟩) | ⟨i,h⟩)
  · exact LinkedFence.arc_adj (P := (E.rows.paths i).toDirWalk) h
  · exact LinkedFence.arc_adj (P := (E.cols.paths i).toDirWalk) h
  · exact LinkedFence.arc_adj (P := (Q.paths i).toDirWalk) h

end GroupOptimization.OuterReturns

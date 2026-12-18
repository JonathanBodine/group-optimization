module

public import GroupOptimization.Statements.LinkedFence
import GroupOptimization.Digraph.WholeRowGrid
import GroupOptimization.EP.WellLinkedFenceSetup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.Flatten

/-! # Closing the well-linked fence

The whole-row grid uses the longitudinal contact hulls as its whole paths.
The staircase changes direction at the first vertex of a rectangle contact.
-/

@[expose] public section

namespace GroupOptimization.LinkedFence

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.OrderedReturns
open scoped Classical

universe u
variable {V : Type u} {D : Digraph V} {p w s d : ℕ}

/- Path-position and clipping lemmas shared with the GridRows and OrderedReturns constructions. -/
private theorem at_arc (P : DirWalk D) (k : ℕ) (hk : k+1 < P.verts.length) :
    P.HasArc P.verts[k] P.verts[k+1] := by
  have h : k < (P.verts.zip P.verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem h

private theorem arc_adj {P : DirWalk D} {x y : V} (h : P.HasArc x y) : D.Adj x y := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact List.isChain_iff_getElem.mp P.chain i (by omega)

private theorem arcs_le {r : ℕ} (U : Linkage D r) : U.arcGraph ≤ D := by
  rintro x y ⟨i, h⟩
  exact arc_adj h

private abbrev pos [DecidableEq V] (P : DirPath D) (v : V) := P.verts.idxOf v

private theorem pos_get [DecidableEq V] (P : DirPath D) (a : Fin P.verts.length) :
    pos P (P.verts.get a) = a := List.get_idxOf P.nodup a

private theorem lookup [DecidableEq V] {P : DirPath D} {x : V} (hx : x ∈ P.verts) :
    P.verts.get ⟨pos P x, List.idxOf_lt_length_of_mem hx⟩ = x := List.idxOf_get _

private theorem infix_offset [DecidableEq V] {I P : DirPath D} (h : I.IsSubpath P) :
    ∃ d, (∀ x ∈ I.verts, pos P x = d + pos I x) ∧ d + I.verts.length ≤ P.verts.length := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨a.length, ?_, by rw [← he]; simp⟩
  intro x hx
  have hdis := (List.nodup_append.mp (he ▸ P.nodup)).1.disjoint
  have hpre : x ∉ a := fun ha => hdis ha hx
  unfold pos
  rw [← he, List.idxOf_append_of_mem (List.mem_append_right _ hx),
    List.idxOf_append_of_notMem hpre]

private theorem unique_row {n : ℕ} (H : Linkage D n) {i k : Fin n} {v : V}
    (hi : v ∈ (H.paths i).verts) (hk : v ∈ (H.paths k).verts) : i = k :=
  Classical.byContradiction fun h => H.disjoint h hi hk

private theorem ordered_pos [DecidableEq V] {P A B : DirPath D}
    (h : PrecedesOn P A B) {v w : V} (hv : v ∈ P.verts) (hw : w ∈ P.verts)
    (ha : v ∈ A.verts) (hb : w ∈ B.verts) : pos P v < pos P w :=
  h _ _ ((lookup hv).symm ▸ ha) ((lookup hw).symm ▸ hb)

private theorem pos_inj [DecidableEq V] {P : DirPath D} {x y : V}
    (hx : x ∈ P.verts) (_hy : y ∈ P.verts) (h : pos P x = pos P y) : x = y :=
  (List.idxOf_inj hx).1 h

private theorem start_pos [DecidableEq V] (P : DirPath D) : pos P P.start = 0 := by
  simpa [DirWalk.start, List.head_eq_getElem] using
    pos_get P ⟨0, List.length_pos_iff.mpr P.nonempty⟩

private theorem finish_pos [DecidableEq V] (P : DirPath D) :
    pos P P.finish = P.verts.length - 1 := by
  have hp := List.length_pos_iff.mpr P.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using
    pos_get P ⟨P.verts.length-1, by omega⟩

private theorem start_mem (P : DirPath D) : P.start ∈ P.verts := List.head_mem _

private theorem finish_mem (P : DirPath D) : P.finish ∈ P.verts := List.getLast_mem _

private theorem sub_pos [DecidableEq V] {Q P : DirPath D} (sub : Q.IsSubpath P)
    {x y} (hx : x ∈ Q.verts) (hy : y ∈ Q.verts) : pos Q x ≤ pos Q y ↔ pos P x ≤ pos P y := by
  obtain ⟨o,h,_⟩ := infix_offset sub
  rw [h x hx,h y hy,Nat.add_le_add_iff_left]

private abbrev Hits (P : DirPath D) (Z : Set V) := ∃ x ∈ P.verts, x ∈ Z

private theorem extremePositions [DecidableEq V] (P : DirPath D) (Z : Set V) (hit : Hits P Z) :
    ∃ a b : Fin P.verts.length, P.verts.get a ∈ Z ∧ P.verts.get b ∈ Z ∧
      ∀ i : Fin P.verts.length, P.verts.get i ∈ Z → a ≤ i ∧ i ≤ b := by
  classical
  let I := Finset.univ.filter (fun i : Fin P.verts.length ↦ P.verts.get i ∈ Z)
  obtain ⟨x,hx,hz⟩ := hit
  let i : Fin P.verts.length := ⟨pos P x,List.idxOf_lt_length_of_mem hx⟩
  have ne : I.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,(lookup hx).symm ▸ hz⟩⟩
  exact ⟨I.min' ne,I.max' ne,(Finset.mem_filter.mp (I.min'_mem ne)).2,
    (Finset.mem_filter.mp (I.max'_mem ne)).2,fun i h ↦
      ⟨Finset.min'_le I i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
       Finset.le_max' I i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩⟩

private def ConvexOn [DecidableEq V] (P : DirPath D) (Z : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ P.verts → y ∈ P.verts → z ∈ P.verts →
    pos P x ≤ pos P y → pos P y ≤ pos P z → x ∈ Z → z ∈ Z → y ∈ Z

private theorem hull_iff [DecidableEq V] {P : DirPath D} {T : Set V} {x : V} :
    x ∈ contactHull P T ↔ x ∈ P.verts ∧
    (∃ a ∈ P.verts, a ∈ T ∧ pos P a ≤ pos P x) ∧ (∃ b ∈ P.verts, b ∈ T ∧ pos P x ≤ pos P b) := by
  constructor
  · rintro ⟨a,i,b,ha,hb,h₁,rfl,h₂⟩
    exact ⟨List.get_mem ..,⟨_,List.get_mem ..,h₁,by rwa [pos_get,pos_get]⟩,
      ⟨_,List.get_mem ..,h₂,by rwa [pos_get,pos_get]⟩⟩
  · rintro ⟨hx,⟨a,ha,at',la⟩,b,hb,bt,lb⟩
    exact ⟨⟨_,List.idxOf_lt_length_of_mem ha⟩,⟨_,List.idxOf_lt_length_of_mem hx⟩,
      ⟨_,List.idxOf_lt_length_of_mem hb⟩,la,lb,(lookup ha).symm ▸ at',lookup hx,(lookup hb).symm ▸ bt⟩

private theorem hull_convex [DecidableEq V] (P : DirPath D) (T : Set V) : ConvexOn P (contactHull P T) := by
  intro x y z _ hy _ h₁ h₂ hx hz
  obtain ⟨a,ha,at',la⟩ := (hull_iff.mp hx).2.1
  obtain ⟨b,hb,bt,lb⟩ := (hull_iff.mp hz).2.2
  exact hull_iff.mpr ⟨hy,⟨a,ha,at',la.trans h₁⟩,b,hb,bt,h₂.trans lb⟩

private theorem hull_self [DecidableEq V] {P : DirPath D} {T : Set V} {x}
    (hx : x ∈ P.verts) (ht : x ∈ T) : x ∈ contactHull P T :=
  hull_iff.mpr ⟨hx,⟨x,hx,ht,le_rfl⟩,x,hx,ht,le_rfl⟩

private theorem slice_exact [DecidableEq V] (P : DirPath D) (a b : Fin P.verts.length) (hab : a ≤ b) :
    ∃ I : DirPath D, I.IsSubpath P ∧ I.start = P.verts.get a ∧ I.finish = P.verts.get b ∧
      ∀ x, x ∈ I.verts ↔ x ∈ P.verts ∧ a.val ≤ pos P x ∧ pos P x ≤ b.val := by
  let l := (P.verts.drop a).take (b.val-a.val+1)
  have len : l.length = b.val-a.val+1 := by
    simp only [l,List.length_take,List.length_drop]; omega
  have non : l ≠ [] := List.length_pos_iff.mp (by omega)
  have sub : l <:+: P.verts := ((P.verts.drop a).take_prefix _).isInfix.trans (P.verts.drop_suffix _).isInfix
  let I : DirPath D := ⟨⟨l,non,P.chain.infix sub⟩,sub.nodup P.nodup⟩
  refine ⟨I,sub,?_,?_,?_⟩
  · change l.head non = _
    simp [List.head_eq_getElem, l, List.get_eq_getElem]
  · change l.getLast non = _
    simp only [List.getLast_eq_getElem, len, l, List.getElem_take, List.getElem_drop,
      List.get_eq_getElem]
    congr 1; omega
  · intro x
    change x ∈ l ↔ _
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      have hbnd := hi
      rw [len] at hbnd
      have hpos : pos P l[i] = a.val+i := by
        simp only [l,List.getElem_take,List.getElem_drop]
        exact pos_get P ⟨_,by omega⟩
      exact ⟨sub.sublist.subset hx,by omega,by omega⟩
    · rintro ⟨hx,ha,hb⟩
      let t := pos P x - a.val
      have ht : t < l.length := by rw [len]; dsimp [t]; omega
      have idx : a.val + t = pos P x := Nat.add_sub_of_le ha
      apply List.mem_iff_getElem.mpr
      refine ⟨t,ht,?_⟩
      simp only [l,List.getElem_take,List.getElem_drop]
      simpa only [idx] using! (lookup hx)

private theorem clip_exists [DecidableEq V] {P : DirPath D} {Z : Set V}
    (hit : Hits P Z) (conv : ConvexOn P Z) : ∃ I, IsClip I P Z := by
  obtain ⟨a,b,ha,hb,bound⟩ := extremePositions P Z hit
  obtain ⟨I,sub,_,_,mem⟩ := slice_exact P a b (bound b hb).1
  refine ⟨I,sub,fun x ↦ (mem x).trans ⟨?_,?_⟩⟩
  · rintro ⟨hx,h₁,h₂⟩
    exact ⟨hx,conv (List.get_mem ..) hx (List.get_mem ..) (by rwa [pos_get]) (by rwa [pos_get]) ha hb⟩
  · rintro ⟨hx,hz⟩
    exact ⟨hx,bound ⟨_,List.idxOf_lt_length_of_mem hx⟩ ((lookup hx).symm ▸ hz)⟩

private def ofPieces {l m : ℕ} (P : Linkage D m) (e : Fin l ↪ Fin m) (Q : Fin l → DirPath D)
    (sub : ∀ i, (Q i).IsSubpath (P.paths (e i))) : Linkage D l where
  paths := Q
  disjoint := fun i j h _ hx hy ↦ P.disjoint (e.injective.ne h) ((sub i).sublist.subset hx)
    ((sub j).sublist.subset hy)

private theorem arc_pos [DecidableEq V] {P : DirPath D} {x y : V}
    (h : P.toDirWalk.HasArc x y) :
    x ∈ P.verts ∧ y ∈ P.verts ∧ pos P y = pos P x + 1 := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  have hnext : i + 1 < P.verts.length := by omega
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨List.getElem_mem hi.1, List.getElem_mem hnext,
    (pos_get P ⟨i+1, hnext⟩).trans (congrArg (·+1) (pos_get P ⟨i,hi.1⟩)).symm⟩

private theorem arc_of_pos [DecidableEq V] {P : DirPath D} {x y : V}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (h : pos P y = pos P x + 1) :
    P.toDirWalk.HasArc x y := by
  have hb := List.idxOf_lt_length_of_mem hy
  have hi : pos P x + 1 < P.verts.length := h ▸ hb
  have ha := at_arc P.toDirWalk (pos P x) hi
  have ey : P.verts[pos P x + 1] = y := by
    trans P.verts[pos P y]
    · congr 1; omega
    · exact lookup hy
  simpa only [show P.verts[pos P x] = x from lookup hx, ey] using ha

private theorem carries_arc [DecidableEq V] {I P : DirPath D} (hI : I.IsSubpath P)
    {x y : V} (ha : I.toDirWalk.HasArc x y) : P.toDirWalk.HasArc x y := by
  obtain ⟨hx,hy,he⟩ := arc_pos ha
  obtain ⟨d,hd,_⟩ := infix_offset hI
  exact arc_of_pos (hI.sublist.subset hx) (hI.sublist.subset hy)
    (by rw [hd _ hy, hd _ hx, he]; omega)

private theorem chunk_sub (L : List (List V)) {l : List V} (hl : l ∈ L) : l <:+: L.flatten := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hl
  exact ⟨a.flatten,b.flatten,by simp [List.append_assoc]⟩

private theorem chunk_pos [DecidableEq V] (L : List (List V)) (nd : L.flatten.Nodup)
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i < j)
    {x y : V} (hx : x ∈ L[i]) (hy : y ∈ L[j]) : L.flatten.idxOf x < L.flatten.idxOf y := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons l L ih =>
    simp only [List.flatten_cons] at nd ⊢
    obtain ⟨_,hn,hd⟩ := List.nodup_append'.mp nd
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j < L.length := Nat.lt_of_succ_lt_succ hj
      have hym : y ∈ L.flatten := List.mem_flatten.mpr ⟨_,List.getElem_mem hj',hy⟩
      have hy' : y ∉ l := fun h => hd h hym
      rw [List.idxOf_append_of_notMem hy']
      cases i with
      | zero =>
        rw [List.idxOf_append_of_mem (show x ∈ l from hx)]
        have := List.idxOf_lt_length_of_mem (show x ∈ l from hx)
        omega
      | succ i =>
        have hi' : i < L.length := Nat.lt_of_succ_lt_succ hi
        have hxm : x ∈ L.flatten := List.mem_flatten.mpr ⟨_,List.getElem_mem hi',hx⟩
        rw [List.idxOf_append_of_notMem (fun h => hd h hxm)]
        exact Nat.add_lt_add_left (ih hn i j hi' hj' (by omega) hx hy) _

private theorem hulls [DecidableEq V] {L : Linkage D p} {T : Linkage D w} {M : Linkage D s}
    (hw : 0 < w) (sel : OrderedSelection L T M) :
    ∃ H : Linkage D p, (∀ j, IsClip (H.paths j) (L.paths j)
      (contactHull (L.paths j) {x | T.UsesVertex x})) ∧ GridRows.IsSegmentation H T := by
  have hit (j : Fin p) := sel.1 j ⟨0,hw⟩
  have ex (j : Fin p) : ∃ P, IsClip P (L.paths j)
      (contactHull (L.paths j) {v | T.UsesVertex v}) := by
    obtain ⟨v,hv,ht⟩ := hit j
    exact clip_exists ⟨v,hv,hull_self hv ⟨⟨0,hw⟩,ht⟩⟩ (hull_convex ..)
  choose P hP using ex
  let H := ofPieces L (Function.Embedding.refl _) P (fun j ↦ (hP j).1)
  refine ⟨H,hP,?_⟩
  intro j
  have both (i : Fin w) : ∃ v ∈ (H.paths j).verts, v ∈ (T.paths i).verts := by
    obtain ⟨v,hv,ht⟩ := sel.1 j i
    exact ⟨v,((hP j).2 v).mpr ⟨hv,hull_self hv ⟨i,ht⟩⟩,ht⟩
  have exB (i : Fin w) : ∃ Q, IsClip Q (H.paths j)
      (contactHull (H.paths j) {v | v ∈ (T.paths i).verts}) := by
    obtain ⟨v,hv,ht⟩ := both i
    exact clip_exists ⟨v,hv,hull_self hv ht⟩ (hull_convex ..)
  choose Q hQ using exB
  have dis {i k : Fin w} (lt : i < k) : (Q i).verts.Disjoint (Q k).verts := by
    intro x hx hk
    obtain ⟨_,_,z,hz,ht,hxz⟩ := hull_iff.mp (((hQ i).2 x).mp hx).2
    obtain ⟨_,⟨y,hy,hyT,hyx⟩,_⟩ := hull_iff.mp (((hQ k).2 x).mp hk).2
    have sub : (H.paths j).IsSubpath (L.paths j) := (hP j).1
    have cmp := ordered_pos (sel.2.1 j i k lt) (sub.sublist.subset hz) (sub.sublist.subset hy) ht hyT
    exact cmp.not_ge ((sub_pos sub hy hz).mp (hyx.trans hxz))
  let B : Linkage D w := ⟨Q,fun i k ne ↦ (lt_or_gt_of_ne ne).elim dis (fun h ↦ (dis h).symm)⟩
  refine ⟨B,fun i ↦ ⟨(hQ i).1,?_,?_⟩⟩
  · obtain ⟨v,hv,ht⟩ := both i
    exact ⟨v,((hQ i).2 v).mpr ⟨hv,hull_self hv ht⟩,ht⟩
  · intro v hv ht
    exact ((hQ i).2 v).mpr ⟨hv,hull_self hv ht⟩

/-- Two infixes in a simple path are nested when the smaller one's ends are contained. -/
private theorem infix_between [DecidableEq V] {I Q P : DirPath D} (iP : I.IsSubpath P)
    (qP : Q.IsSubpath P) (hs : I.start ∈ Q.verts) (hf : I.finish ∈ Q.verts) : I.IsSubpath Q := by
  obtain ⟨a,ha,_⟩ := infix_offset iP
  obtain ⟨b,hb,_⟩ := infix_offset qP
  have first := (ha _ (start_mem I)).symm.trans (hb _ hs)
  have last := (ha _ (finish_mem I)).symm.trans (hb _ hf)
  rw [start_pos,Nat.add_zero] at first
  rw [finish_pos] at last
  let l := (Q.verts.drop (pos Q I.start)).take I.verts.length
  have hp := List.length_pos_iff.mpr I.nonempty
  have lt := List.idxOf_lt_length_of_mem hf
  change pos Q I.finish < Q.verts.length at lt
  have len : l.length = I.verts.length := by simp only [l,List.length_take,List.length_drop]; omega
  have eq : I.verts = l := by
    apply List.ext_getElem len.symm
    intro k hk hl
    simp only [l,List.getElem_take,List.getElem_drop]
    apply pos_inj (P := P) (iP.sublist.subset (List.getElem_mem hk))
      (qP.sublist.subset (List.getElem_mem _))
    rw [ha _ (List.getElem_mem _),hb _ (List.getElem_mem _),
      show pos I I.verts[k] = k from pos_get I ⟨_,hk⟩,
      show pos Q Q.verts[pos Q I.start+k] = pos Q I.start+k from pos_get Q ⟨_,by omega⟩]
    omega
  change I.verts <:+: Q.verts
  rw [eq]
  exact ((Q.verts.drop _).take_prefix _).isInfix.trans (Q.verts.drop_suffix _).isInfix

private structure Line (D : Digraph V) (d : ℕ) where
  path : DirPath D
  mark : Fin d → DirPath D
  sub : ∀ k, (mark k).IsSubpath path
  order : ∀ i j, i < j → PrecedesOn path (mark i) (mark j)

namespace Line
variable [DecidableEq V]

/-- Boundary zero is the head. Boundary i+1 is the head of mark i.
The boundary after the last mark is just past the end of the list. -/
private def cut (A : Line D d) : ℕ → ℕ
  | 0 => 0
  | k+1 => if h : k < d then pos A.path (A.mark ⟨k,h⟩).start else A.path.verts.length

private theorem cut_mark (A : Line D d) (k : Fin d) : A.cut (k.val+1) = pos A.path (A.mark k).start := by
  simp [cut,k.isLt]

private theorem cut_end (A : Line D d) : A.cut (d+1) = A.path.verts.length := by simp [cut]

omit [DecidableEq V] in
private theorem mem_mark (A : Line D d) {k : Fin d} {x : V} (hx : x ∈ (A.mark k).verts) :
    x ∈ A.path.verts := (A.sub k).sublist.subset hx

private theorem cut_bounds (A : Line D d) {k : Fin d} {x : V} (hx : x ∈ (A.mark k).verts) :
    A.cut (k.val+1) ≤ pos A.path x ∧ pos A.path x < A.cut (k.val+2) := by
  constructor
  · rw [A.cut_mark]
    apply (sub_pos (A.sub k) (start_mem _) hx).mp
    simp [start_pos]
  · by_cases h : k.val+1 < d
    · let l : Fin d := ⟨k.val+1,h⟩
      exact (A.cut_mark l).symm ▸ ordered_pos (A.order k l (Nat.lt_succ_self _))
        (A.mem_mark hx) (A.mem_mark (start_mem _)) hx (start_mem _)
    · simp only [cut,dite_eq_right h]
      exact List.idxOf_lt_length_of_mem (A.mem_mark hx)

private theorem cut_mono (A : Line D d) : Monotone A.cut := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    by_cases h : k < d
    · exact (A.cut_bounds (k := ⟨k,h⟩) (start_mem _)).1.trans
        (A.cut_bounds (k := ⟨k,h⟩) (start_mem _)).2.le
    · simp [cut,h,show ¬ k+1 < d by omega]

private theorem cut_le (A : Line D d) (n : ℕ) : A.cut n ≤ A.path.verts.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    by_cases h : k < d
    · exact ((A.cut_mark ⟨k,h⟩).trans_lt
        (List.idxOf_lt_length_of_mem (A.mem_mark (start_mem _)))).le
    · simp [cut,h]

/-- Half-open line portion, nonempty because it contains the specified mark. -/
private theorem portion (A : Line D d) (a b : ℕ) (k : Fin d) (ha : a ≤ k.val+1) (hb : k.val+1 < b) :
    ∃ Q : DirPath D, Q.IsSubpath A.path ∧
      pos A.path Q.start = A.cut a ∧ pos A.path Q.finish + 1 = A.cut b ∧
      (∀ j : Fin d, (a ≤ j.val+1 ∧ j.val+1 < b) → (A.mark j).IsSubpath Q) ∧
      ∀ (j : Fin d) x, x ∈ (A.mark j).verts → x ∈ Q.verts → a ≤ j.val+1 ∧ j.val+1 < b := by
  have range (j : Fin d) {x} (hx : x ∈ (A.mark j).verts) (h : a ≤ j.val+1 ∧ j.val+1 < b) :
      A.cut a ≤ pos A.path x ∧ pos A.path x < A.cut b :=
    ⟨(A.cut_mono h.1).trans (A.cut_bounds hx).1,
      (A.cut_bounds hx).2.trans_le (A.cut_mono h.2)⟩
  have fit := range k (start_mem _) ⟨ha,hb⟩
  have endFit := A.cut_le b
  let u : Fin A.path.verts.length := ⟨A.cut a,by omega⟩
  let v : Fin A.path.verts.length := ⟨A.cut b-1,by omega⟩
  obtain ⟨Q,sub,head,foot,mem⟩ := slice_exact A.path u v (show u.val ≤ v.val by dsimp [u,v]; omega)
  refine ⟨Q,sub,by rw [head,pos_get],?_,?_,?_⟩
  · rw [foot,pos_get]; dsimp [v]; omega
  · intro j h
    apply infix_between (A.sub j) sub
    all_goals
      apply (mem _).mpr
      first
      | have hr := range j (start_mem _) h
        exact ⟨A.mem_mark (start_mem _),hr.1,by dsimp [v]; omega⟩
      | have hr := range j (finish_mem _) h
        exact ⟨A.mem_mark (finish_mem _),hr.1,by dsimp [v]; omega⟩
  · intro j x hm hq
    obtain ⟨_,lo,hi⟩ := (mem x).mp hq
    change A.cut a ≤ _ at lo
    change _ ≤ A.cut b-1 at hi
    have bounds := A.cut_bounds hm
    constructor
    · by_contra! bad
      have := A.cut_mono (show j.val+2 ≤ a by omega)
      omega
    · by_contra! bad
      have := A.cut_mono bad
      omega

end Line

/-- A half-open portion of a numbered rectangle line. Labels of grid lines start at one.
Zero and d+1 also serve as the two outer cuts of a line. -/
private structure Band where
  vertical : Bool
  label : ℕ
  lo : ℕ
  hi : ℕ

private def Band.has (B : Band) (j : ℕ) : Prop := B.lo ≤ j ∧ j < B.hi

private def Band.compatible (P Q : Band) : Prop :=
  if P.vertical = Q.vertical then P.label = Q.label else P.has Q.label ∧ Q.has P.label

private def base (s t : ℕ) := t*(s+1)
private def side (s : ℕ) := (s+1)*(s+1)

/-- At each stage the even piece descends on the current column. The odd piece
shifts to the next block of columns. Larger track labels shift on earlier rows. -/
private def track (s i j : ℕ) : Band :=
  let x := base s (i/2)
  if i%2=0 then ⟨true,x+j+1,x-j,if i/2=s then side s+1 else x+s+1-j⟩
  else ⟨false,x+s+1-j,x+j+1,x+s+1+j+1⟩

/-- The stage starts with a horizontal crossing of the descending pieces.
A vertical crossing then meets the shifts in reverse track order. -/
private def testBand (s i : ℕ) : Band :=
  let x := base s (i/2)
  if i%2=0 then ⟨false,x+1,x+1,x+s+1⟩ else ⟨true,x+s+1,x+2,x+s+2⟩

private theorem block_gap (s a b : ℕ) :
    (a+1 < b ∧ base s a + 2*(s+1) ≤ base s b) ∨
    (a+1 = b ∧ base s a + (s+1) = base s b) ∨
    (a = b ∧ base s a = base s b) ∨
    (b+1 = a ∧ base s b + (s+1) = base s a) ∨
    (b+1 < a ∧ base s b + 2*(s+1) ≤ base s a) := by
  have add (i k : ℕ) : base s (i+k) = base s i+k*(s+1) := Nat.add_mul ..
  have mono {i k : ℕ} (h : i ≤ k) : base s i ≤ base s k := Nat.mul_le_mul_right _ h
  rcases lt_trichotomy a b with lt | rfl | gt
  · rcases Nat.eq_or_lt_of_le lt with eq | sep
    · exact Or.inr (Or.inl ⟨eq,by rw [← eq]; simp [base,Nat.succ_mul]⟩)
    · exact Or.inl ⟨sep,add a 2 ▸ mono sep⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · rcases Nat.eq_or_lt_of_le gt with eq | sep
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eq,by rw [← eq]; simp [base,Nat.succ_mul]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sep,add b 2 ▸ mono sep⟩)))

private theorem base_limits {s i : ℕ} (h : i ≤ s) :
    base s i + (s+1) ≤ side s ∧ (0 < i → s+1 ≤ base s i) := by
  constructor
  · simpa [base,side,Nat.add_mul] using Nat.mul_le_mul_right (s+1) (Nat.succ_le_succ h)
  · intro hi
    simpa [base] using Nat.mul_le_mul_right (s+1) hi

private theorem track_label {s i j : ℕ} (hi : i ≤ 2*s) (hj : j < s) :
    0 < (track s i j).label ∧ (track s i j).label ≤ side s := by
  have := base_limits (s := s) (show i/2 ≤ s by omega)
  unfold track
  split <;> dsimp only <;> omega

private theorem test_label {s i : ℕ} (hi : i < 2*s) :
    0 < (testBand s i).label ∧ (testBand s i).label ≤ side s := by
  have := base_limits (s := s) (show i/2 ≤ s by omega)
  unfold testBand
  split <;> dsimp only <;> omega

private theorem track_meets_test {s i j : ℕ} (hi : i < 2*s) (hj : j < s) :
    (track s i j).vertical ≠ (testBand s i).vertical ∧
    (track s i j).has (testBand s i).label ∧ (testBand s i).has (track s i j).label := by
  have h : i/2 ≠ s := by omega
  by_cases par : i%2=0 <;> simp [Band.has,track,testBand,par,h] <;> omega

private theorem final_meets {s j : ℕ} (hj : j < s) :
    (track s (2*s) j).has (side s) := by
  have := base_limits (s := s) (i := s) le_rfl
  simp [track,Band.has,Nat.mul_comm 2 s]; omega

private theorem track_unique {s i k j l : ℕ} (hi : i ≤ 2*s) (hk : k ≤ 2*s) (hj : j < s)
    (hl : l < s) (over : (track s i j).compatible (track s k l)) : i=k ∧ j=l := by
  have a := base_limits (s := s) (show i/2 ≤ s by omega)
  have b := base_limits (s := s) (show k/2 ≤ s by omega)
  have gap := block_gap s (i/2) (k/2)
  by_cases ip : i%2=0 <;> by_cases kp : k%2=0 <;>
    simp [Band.compatible,Band.has,track,ip,kp] at over <;>
    (repeat' split at over) <;> omega

private theorem test_unique {s i k : ℕ} (hi : i < 2*s) (hk : k < 2*s)
    (over : (testBand s i).compatible (testBand s k)) : i=k := by
  have gap := block_gap s (i/2) (k/2)
  by_cases ip : i%2=0 <;> by_cases kp : k%2=0 <;>
    simp [Band.compatible,Band.has,testBand,ip,kp] at over <;> omega

private theorem crossing_layer {s i k j : ℕ} (hi : i < 2*s) (hk : k ≤ 2*s) (hj : j < s)
    (over : (testBand s i).compatible (track s k j)) : i=k := by
  have gap := block_gap s (i/2) (k/2)
  have a := base_limits (s := s) (show k/2 ≤ s by omega)
  by_cases ip : i%2=0 <;> by_cases kp : k%2=0 <;>
    simp [Band.compatible,Band.has,testBand,track,ip,kp] at over <;> (repeat' split at over) <;> omega

private theorem next_turn {s i j : ℕ} (hi : i < 2*s) (_hj : j < s) :
    let P := track s i j
    let Q := track s (i+1) j
    P.vertical ≠ Q.vertical ∧ P.hi = Q.label ∧ Q.lo = P.label := by
  by_cases par : i%2=0
  · have eq : (i+1)/2=i/2 := by omega
    simp [track,par,show (i+1)%2≠0 by omega,eq,show i/2≠s by omega]
  · have eq : (i+1)/2=i/2+1 := by omega
    have b : base s (i/2+1) = base s (i/2)+s+1 := by simp [base,Nat.add_mul,Nat.add_assoc]
    simp [track,par,show (i+1)%2=0 by omega,eq,b]

private theorem track_order {s i j l : ℕ} (hj : j<l) (hl : l<s) :
    if i%2=0 then (track s i j).label < (track s i l).label
    else (track s i l).label < (track s i j).label := by
  split <;> rename_i h <;> simp [track,h] <;> omega

private structure Square (D : Digraph V) (d : ℕ) where
  family : Bool → Linkage D d
  mark : Bool → Fin d → Fin d → DirPath D
  sub : ∀ o j k, (mark o j k).IsSubpath ((family o).paths j)
  swap : ∀ o j k, mark o j k = mark (!o) k j
  common : ∀ o j k x, x ∈ ((family o).paths j).verts → x ∈ ((family (!o)).paths k).verts →
    x ∈ (mark o j k).verts
  order : ∀ o j i k, i < k → PrecedesOn ((family o).paths j) (mark o j i) (mark o j k)

private def Square.line (A : Square D d) (o : Bool) (j : Fin d) : Line D d :=
  ⟨(A.family o).paths j,A.mark o j,A.sub o j,A.order o j⟩

private structure Piece [DecidableEq V] (A : Square D d) (B : Band) where
  idx : Fin d
  label : idx.val+1 = B.label
  path : DirPath D
  sub : path.IsSubpath ((A.family B.vertical).paths idx)
  head : pos ((A.family B.vertical).paths idx) path.start = (A.line B.vertical idx).cut B.lo
  foot : pos ((A.family B.vertical).paths idx) path.finish + 1 = (A.line B.vertical idx).cut B.hi
  contains : ∀ j, B.has (j.val+1) → (A.mark B.vertical idx j).IsSubpath path
  onlyAt : ∀ j x, x ∈ (A.mark B.vertical idx j).verts → x ∈ path.verts → B.has (j.val+1)

private noncomputable def makePiece [DecidableEq V] (A : Square D d) (B : Band)
    (bound : 0 < B.label ∧ B.label ≤ d) (hit : ∃ k : Fin d, B.has (k.val+1)) : Piece A B :=
  let idx : Fin d := ⟨B.label-1,by omega⟩
  let k := hit.choose
  let ex := (A.line B.vertical idx).portion B.lo B.hi k hit.choose_spec.1 hit.choose_spec.2
  ⟨idx,by dsimp [idx]; omega,ex.choose,ex.choose_spec.1,ex.choose_spec.2.1,
    ex.choose_spec.2.2.1,ex.choose_spec.2.2.2.1,ex.choose_spec.2.2.2.2⟩

namespace Piece
variable [DecidableEq V]

private theorem opposite {b c : Bool} (h : b ≠ c) : c = !b := by cases b <;> cases c <;> simp_all

private theorem cross {A : Square D d} {B C : Band} (P : Piece A B) (Q : Piece A C) (ne : B.vertical ≠ C.vertical) :
    A.mark B.vertical P.idx Q.idx = A.mark C.vertical Q.idx P.idx := by
  rw [A.swap B.vertical,← opposite ne]

private theorem cross_mem {A : Square D d} {B C : Band} (P : Piece A B) (Q : Piece A C) (ne : B.vertical ≠ C.vertical)
    {x} (hp : x ∈ P.path.verts) (hq : x ∈ Q.path.verts) : x ∈ (A.mark B.vertical P.idx Q.idx).verts :=
  A.common _ _ _ x (P.sub.sublist.subset hp) (opposite ne ▸ Q.sub.sublist.subset hq)

private theorem compatible {A : Square D d} {B C : Band} (P : Piece A B) (Q : Piece A C) {x} (hp : x ∈ P.path.verts)
    (hq : x ∈ Q.path.verts) : B.compatible C := by
  unfold Band.compatible
  split
  · rename_i e
    have eq := unique_row (A.family B.vertical) (P.sub.sublist.subset hp)
      (show x ∈ ((A.family B.vertical).paths Q.idx).verts from e ▸ Q.sub.sublist.subset hq)
    rw [← P.label,← Q.label,eq]
  · rename_i ne
    have h := P.cross_mem Q ne hp hq
    exact ⟨Q.label ▸ P.onlyAt _ x h hp, P.label ▸ Q.onlyAt _ x ((P.cross Q ne) ▸ h) hq⟩

private theorem connect {A : Square D d} {B C : Band} (P : Piece A B) (Q : Piece A C) (ne : B.vertical ≠ C.vertical)
    (stop : B.hi = C.label) (start : C.lo = B.label) : D.Adj P.path.finish Q.path.start := by
  let I := A.mark B.vertical P.idx Q.idx
  have hI : I.IsSubpath ((A.family B.vertical).paths P.idx) := A.sub ..
  have hJ : I.IsSubpath ((A.family C.vertical).paths Q.idx) := by
    dsimp only [I]; rw [P.cross Q ne]; exact A.sub ..
  have eq : Q.path.start = I.start := by
    apply pos_inj (Q.sub.sublist.subset (start_mem _)) (hJ.sublist.subset (start_mem _))
    rw [Q.head,start,← P.label,Line.cut_mark]
    exact congrArg (fun I ↦ pos _ I.start) (P.cross Q ne).symm
  rw [eq]
  apply arc_adj (P := ((A.family B.vertical).paths P.idx).toDirWalk)
  apply arc_of_pos (P.sub.sublist.subset (finish_mem _)) (hI.sublist.subset (start_mem _))
  simpa only [stop,← Q.label,Line.cut_mark,Square.line,I] using P.foot.symm

end Piece

private def labelIdx {n d : ℕ} (h : 0<n ∧ n≤d) : Fin d := ⟨n-1,by omega⟩

private theorem idx_label {n d : ℕ} (h : 0<n ∧ n≤d) : (labelIdx h).val+1 = n := by
  dsimp [labelIdx]; omega

private noncomputable def tread [DecidableEq V] (A : Square D (side s)) (j : Fin s)
    (i : Fin (2*s+1)) : Piece A (track s i j) := by
  apply makePiece A _ (track_label (by omega) j.isLt)
  rcases lt_or_eq_of_le (show i.val ≤ 2*s by omega) with h | e
  · exact ⟨labelIdx (test_label h),(idx_label (test_label h)).symm ▸ (track_meets_test h j.isLt).2.1⟩
  · have bd : 0 < side s ∧ side s ≤ side s := ⟨Nat.mul_pos (by omega) (by omega),le_rfl⟩
    exact ⟨labelIdx bd,(idx_label bd).symm ▸ e.symm ▸ final_meets j.isLt⟩

private noncomputable def rail [DecidableEq V] (A : Square D (side s)) (hs : 0<s) (i : Fin (2*s)) :
    Piece A (testBand s i) := by
  apply makePiece A _ (test_label i.isLt)
  have bd := track_label i.isLt.le hs
  exact ⟨labelIdx bd,(idx_label bd).symm ▸ (track_meets_test i.isLt hs).2.2⟩

/-- Concatenate disjoint, nonempty half-open pieces, retaining their order and both ends. -/
private theorem stitch [DecidableEq V] {m : ℕ} (Q : Fin (m+1) → DirPath D)
    (dis : Pairwise fun i j ↦ (Q i).verts.Disjoint (Q j).verts)
    (step : ∀ i j : Fin (m+1), i.val+1=j.val → D.Adj (Q i).finish (Q j).start) :
    ∃ P : DirPath D, P.start=(Q 0).start ∧ P.finish=(Q (Fin.last m)).finish ∧
      (∀ i, (Q i).IsSubpath P) ∧ (∀ x ∈ P.verts, ∃ i, x ∈ (Q i).verts) ∧
      ∀ i j, i<j → PrecedesOn P (Q i) (Q j) := by
  let L := List.ofFn (fun i ↦ (Q i).verts)
  have mem (i) : (Q i).verts ∈ L := List.mem_ofFn.mpr ⟨i,rfl⟩
  have ne : L.flatten ≠ [] := List.flatten_ne_nil_iff.mpr ⟨_,mem 0,(Q 0).nonempty⟩
  have nd : L.flatten.Nodup := by
    rw [List.nodup_flatten]
    exact ⟨fun l hl ↦ by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact (Q i).nodup,
      List.pairwise_ofFn.mpr fun _ _ lt ↦ dis lt.ne⟩
  have ch : L.flatten.IsChain D.Adj := by
    apply (List.isChain_flatten (fun h ↦ by
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show [] ∈ L from h)
      exact (Q i).nonempty hi)).mpr
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact (Q i).chain
    · apply List.isChain_iff_getElem.mpr
      intro a ha
      have hb : a+1 < m+1 := by simpa only [L,List.length_ofFn] using ha
      let i : Fin (m+1) := ⟨a,by omega⟩
      let j : Fin (m+1) := ⟨a+1,hb⟩
      simp only [L,List.getElem_ofFn]
      change ∀ x ∈ (Q i).verts.getLast?, ∀ y ∈ (Q j).verts.head?, D.Adj x y
      simpa only [List.getLast?_eq_some_getLast (Q i).nonempty,List.head?_eq_some_head (Q j).nonempty,
        Option.mem_some_iff,forall_eq',DirWalk.start,DirWalk.finish] using step i j rfl
  let P : DirPath D := ⟨⟨L.flatten,ne,ch⟩,nd⟩
  refine ⟨P,?_,?_,fun i ↦ chunk_sub L (mem i),?_,?_⟩
  · change L.flatten.head ne = _
    simp [L,List.ofFn_succ,List.head_append_of_ne_nil,(Q 0).nonempty,DirWalk.start]
  · change L.flatten.getLast ne = _
    have he : L = (List.ofFn (fun i : Fin m ↦ (Q i.castSucc).verts)) ++ [(Q (Fin.last m)).verts] := by
      exact (List.ofFn_succ' _).trans (List.concat_eq_append ..)
    simp only [he,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.getLast_append_of_ne_nil _ (Q _).nonempty,DirWalk.finish]
  · intro x hx
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i,hm⟩
  · intro i j h a b ha hb
    have hlen : L.length = m+1 := List.length_ofFn
    have hpos := chunk_pos L nd i.val j.val (by omega) (by omega) h
      (by simpa only [L,List.getElem_ofFn] using ha)
      (by simpa only [L,List.getElem_ofFn] using hb)
    change pos P (P.verts.get a) < pos P (P.verts.get b) at hpos
    change a.val < b.val
    simpa only [pos_get] using hpos

private theorem prior_of_sub [DecidableEq V] {P Q I J : DirPath D} (sub : Q.IsSubpath P)
    (ord : PrecedesOn P I J) : PrecedesOn Q I J := by
  intro i j hi hj
  have := ordered_pos ord (sub.sublist.subset (List.get_mem Q.verts i))
    (sub.sublist.subset (List.get_mem Q.verts j)) hi hj
  obtain ⟨o,offset,_⟩ := infix_offset sub
  change i.val < j.val
  simpa only [offset _ (List.get_mem ..),pos_get,Nat.add_lt_add_iff_left] using this

private theorem on_straight [DecidableEq V] {A : Square D d} {B C E : Band}
    (P : Piece A B) (Q : Piece A C) (R : Piece A E) (h : C.label < E.label) :
    PrecedesOn P.path (A.mark B.vertical P.idx Q.idx) (A.mark B.vertical P.idx R.idx) := by
  apply prior_of_sub P.sub
  apply A.order
  change Q.idx.val < R.idx.val
  have := Q.label; have := R.label; omega

/-- Realize the bands by whole contact intervals and concatenate the track pieces.
The final vertical piece runs all the way to the end of its rectangle column. -/
private theorem stair [DecidableEq V] (A : Square D (side s)) (hs : 2≤s) :
    ∃ E : AlternatingFence D (2*s) s, ∃ bottom top : Fin s ↪ Fin (side s),
      ∀ j, (E.cols.paths j).finish = ((A.family true).paths (bottom j)).finish ∧
        (E.cols.paths j).start = ((A.family true).paths (top j)).start := by
  let P := tread A
  let R := rail A (by omega)
  have dis {j l : Fin s} {i k : Fin (2*s+1)} {v : V} (a : v ∈ (P j i).path.verts)
      (b : v ∈ (P l k).path.verts) : i=k ∧ j=l := by
    obtain ⟨eq,eq'⟩ := track_unique (by omega) (by omega) j.isLt l.isLt ((P j i).compatible (P l k) a b)
    exact ⟨Fin.ext eq,Fin.ext eq'⟩
  have ex (j : Fin s) := stitch (fun i ↦ (P j i).path)
    (fun _ _ ne _ a b ↦ ne (dis a b).1) (fun i k eq ↦ by
      have hj := next_turn (show i.val<2*s by omega) j.isLt
      rw [eq] at hj
      exact (P j i).connect (P j k) hj.1 hj.2.1 hj.2.2)
  choose paths head foot sub mem ord using ex
  let C : Linkage D s := ⟨paths, fun i j ne v a b ↦ by
    obtain ⟨k,hk⟩ := mem _ v a
    obtain ⟨l,hl⟩ := mem _ v b
    exact ne (dis hk hl).2⟩
  let H : Linkage D (2*s) := ⟨fun i ↦ (R i).path, fun i k ne v a b ↦ ne (Fin.ext
    (test_unique i.isLt k.isLt ((R i).compatible (R k) a b)))⟩
  let I (i : Fin (2*s)) (j : Fin s) := A.mark (testBand s i).vertical (R i).idx (P j i.castSucc).idx
  have same (i : Fin (2*s)) (j : Fin s) : I i j =
      A.mark (track s i j).vertical (P j i.castSucc).idx (R i).idx :=
    (R i).cross (P j i.castSucc) (track_meets_test i.isLt j.isLt).1.symm
  have row (i : Fin (2*s)) (j : Fin s) : (I i j).IsSubpath (H.paths i) :=
    (R i).contains _ ((P j i.castSucc).label.symm ▸ (track_meets_test i.isLt j.isLt).2.2)
  have piece (i : Fin (2*s)) (j : Fin s) : (I i j).IsSubpath (P j i.castSucc).path := by
    rw [same]
    exact (P j i.castSucc).contains _ ((R i).label.symm ▸ (track_meets_test i.isLt j.isLt).2.1)
  have col (i : Fin (2*s)) (j : Fin s) : (I i j).IsSubpath (C.paths j) :=
    (piece i j).trans (sub j i.castSucc)
  let last := Fin.last (2*s)
  let top (j : Fin s) := (P j 0).idx
  let bot (j : Fin s) := (P j last).idx
  have tlabel (j : Fin s) : (top j).val+1 = j.val+1 := by simpa [top,track,base] using (P j 0).label
  have blabel (j : Fin s) : (bot j).val+1 = base s s+j.val+1 := by
    simpa [bot,last,track,Nat.mul_comm 2 s] using (P j last).label
  have ends (j : Fin s) : (C.paths j).finish = ((A.family true).paths (bot j)).finish ∧
      (C.paths j).start = ((A.family true).paths (top j)).start := by
    constructor
    · change (paths j).finish = _
      rw [foot]
      have h := (P j last).foot
      have hv : (track s last.val j.val).vertical = true := by simp [last,track,Nat.mul_comm 2 s]
      have he : (track s last.val j.val).hi = side s+1 := by simp [last,track,Nat.mul_comm 2 s]
      rw [hv,he,Line.cut_end] at h
      have mem := (P j last).sub.sublist.subset (finish_mem _)
      rw [hv] at mem
      apply pos_inj mem (finish_mem _)
      rw [finish_pos]; change _+1 = ((A.family true).paths (bot j)).verts.length at h
      change pos ((A.family true).paths (bot j)) (P j last).path.finish = ((A.family true).paths (bot j)).verts.length-1
      change pos ((A.family true).paths (bot j)) (P j last).path.finish+1 = _ at h
      omega
    · change (paths j).start = _
      rw [head]
      apply pos_inj ((P j 0).sub.sublist.subset (start_mem _)) (start_mem _)
      rw [(P j 0).head,start_pos]
      simp [track,base,Line.cut]
  refine ⟨⟨H,C,I,row,col,?_,?_,?_,?_⟩,⟨bot,fun j l h ↦ Fin.ext (by
    have := blabel j; have := blabel l; rw [h] at *; omega)⟩,
    ⟨top,fun j l h ↦ Fin.ext (by have := tlabel j; have := tlabel l; rw [h] at *; omega)⟩,ends⟩
  · intro i j v hv hc
    obtain ⟨k,hk⟩ := mem j v hc
    have eq := crossing_layer i.isLt (show k.val ≤ 2*s by omega) j.isLt ((R i).compatible (P j k) hv hk)
    obtain rfl : i.castSucc = k := Fin.ext eq
    exact (R i).cross_mem (P j i.castSucc) (track_meets_test i.isLt j.isLt).1.symm hv hk
  · intro j i k lt a b ha hb
    exact ord j i.castSucc k.castSucc lt a b ((piece i j).sublist.subset ha) ((piece k j).sublist.subset hb)
  · intro i j k lt
    have cmp := track_order (i := i.val) lt k.isLt
    split <;> rename_i h
    · exact on_straight (R i) (P j i.castSucc) (P k i.castSucc) (by simpa [h] using cmp)
    · exact on_straight (R i) (P k i.castSucc) (P j i.castSucc) (by simpa [h] using cmp)
  · intro j k eq
    rw [(ends j).2,(ends k).1] at eq
    have same := unique_row (A.family true) (start_mem ((A.family true).paths (top j)))
      (eq ▸ finish_mem ((A.family true).paths (bot k)))
    have ht := tlabel j
    have hb := blabel k
    rw [same] at ht
    have big := (base_limits (s := s) (i := s) le_rfl).2 (by omega)
    omega

private def castWalk {G : Digraph V} (P : DirWalk D) (arc : ∀ {x y}, P.HasArc x y → G.Adj x y) :
    DirWalk G := ⟨P.verts,P.nonempty,List.isChain_iff_getElem.mpr fun i hi ↦ arc (at_arc P i hi)⟩

private def castPath {G : Digraph V} (P : DirPath D)
    (arc : ∀ {x y}, P.toDirWalk.HasArc x y → G.Adj x y) : DirPath G :=
  ⟨castWalk P.toDirWalk arc,P.nodup⟩

private def castLink {G : Digraph V} {n : ℕ} (P : Linkage D n) (le : P.arcGraph ≤ G) :
    Linkage G n := ⟨fun j ↦ castPath (P.paths j) (fun h ↦ le (show P.arcGraph.Adj _ _ from ⟨j,h⟩)),P.disjoint⟩

private def liftFence {G : Digraph V} {a c : ℕ} (E : AlternatingFence G a c) (le : G ≤ D) :
    AlternatingFence D a c where
  rows := castLink E.rows ((arcs_le _).trans le)
  cols := castLink E.cols ((arcs_le _).trans le)
  contact i j := castPath (E.contact i j) (fun h ↦ le (arc_adj h))
  onRow := E.onRow
  onCol := E.onCol
  allCommon := E.allCommon
  colOrder := E.colOrder
  rowOrder := E.rowOrder
  disjointEnds := E.disjointEnds

private theorem arc_members {a : ℕ} (P : Linkage D a) {x y} (h : P.arcGraph.Adj x y) :
    P.UsesVertex x ∧ P.UsesVertex y := by
  obtain ⟨i,h⟩ := h
  exact ⟨⟨i,(List.of_mem_zip h).1⟩,i,List.mem_of_mem_tail (List.of_mem_zip h).2⟩

private theorem incident (P : DirWalk D) (len : 2 ≤ P.verts.length) {v} (hv : v ∈ P.verts) :
    (∃ y, D.Adj v y) ∨ (∃ x, D.Adj x v) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  cases i with
  | zero => exact Or.inl ⟨_,arc_adj (at_arc P 0 (by omega))⟩
  | succ i => exact Or.inr ⟨_,arc_adj (at_arc P i hi)⟩

private theorem length_of_distinct (P : DirWalk D) {x y} (hx : x ∈ P.verts) (hy : y ∈ P.verts)
    (ne : x ≠ y) : 2 ≤ P.verts.length := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  by_contra! bad
  obtain rfl : i=j := by omega
  exact ne rfl

private theorem fence_incident {a c : ℕ} (F : AlternatingFence D a c) (hc : 2≤c) {x}
    (hx : F.UsesVertex x) : (∃ y, D.Adj x y) ∨ (∃ y, D.Adj y x) := by
  rcases hx with ⟨i,hi⟩ | ⟨j,hj⟩
  · let j : Fin c := ⟨0,by omega⟩
    let k : Fin c := ⟨1,by omega⟩
    have ne : (F.contact i j).start ≠ (F.contact i k).start := by
      intro eq
      have := unique_row F.cols ((F.onCol i j).sublist.subset (start_mem _))
        (eq ▸ (F.onCol i k).sublist.subset (start_mem _))
      exact (show j≠k from Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)) this
    exact incident _ (length_of_distinct _ ((F.onRow i j).sublist.subset (start_mem _))
      ((F.onRow i k).sublist.subset (start_mem _)) ne) hi
  · exact incident _ (length_of_distinct _ (start_mem (F.cols.paths j)) (finish_mem _)
      (F.disjointEnds j j)) hj

private theorem smaller_fence [Fintype V] [DecidableEq V] {L : Linkage D p} {T : Linkage D w}
    {M : Linkage D s} (hs : 2≤s) (hw : 0<w) (sel : OrderedSelection L T M)
    (grid : ∀ (G : Digraph V) (P : Linkage G p) (Q : Linkage G w), GridRows.IsSegmentation P Q →
      GridRows.HasWholeRowGrid P Q (show 0<side s from Nat.mul_pos (by omega) (by omega))) :
    ∃ H : Linkage D p, (∀ j, IsClip (H.paths j) (L.paths j)
        (contactHull (L.paths j) {x | T.UsesVertex x})) ∧
      ∃ E : AlternatingFence D (2*s) s, E.arcGraph ≤ H.arcGraph ⊔ T.arcGraph ∧
        (∀ x, E.UsesVertex x → H.UsesVertex x ∨ T.UsesVertex x) ∧
        ∃ bot top : Fin s ↪ Fin p, ∀ j, (E.cols.paths j).finish = (H.paths (bot j)).finish ∧
          (E.cols.paths j).start = (H.paths (top j)).start := by
  obtain ⟨H,hH,seg⟩ := hulls hw sel
  let G := H.arcGraph ⊔ T.arcGraph
  let P := castLink H (G := G) le_sup_left
  let Q := castLink T (G := G) le_sup_right
  have reseg : GridRows.IsSegmentation P Q := by
    intro i
    obtain ⟨B,hB⟩ := seg i
    have arc : B.arcGraph ≤ G := by
      rintro x y ⟨j,h⟩
      exact Or.inl ⟨i,carries_arc (hB j).1 h⟩
    exact ⟨castLink B arc,hB⟩
  obtain ⟨C,R,I,_,whole,_,_,cross,colord,roword,_,_⟩ := grid G P Q reseg
  choose pick eq using whole
  let orig : Fin (side s) ↪ Fin p := ⟨pick,fun i j he ↦ by
    have e := (eq i).trans ((congrArg P.paths he).trans (eq j).symm)
    exact unique_row C (start_mem (C.paths i)) (e ▸ start_mem (C.paths j))⟩
  let A : Square G (side s) := {
    family := fun o ↦ if o then C else R
    mark := fun o j k ↦ if o then I j k else I k j
    sub := by intro o j k; cases o; exact (cross k j).2.1; exact (cross j k).1
    swap := by intro o j k; cases o <;> rfl
    common := by
      intro o j k x hk hl
      cases o
      · exact (cross k j).2.2 _ hl hk
      · exact (cross j k).2.2 _ hk hl
    order := by intro o j i k lt; cases o; exact colord j i k lt; exact roword j i k lt }
  obtain ⟨E,bot,top,ends⟩ := stair A hs
  let leD : G ≤ D := sup_le (arcs_le H) (arcs_le T)
  let F := liftFence E leD
  refine ⟨H,hH,F,sup_le (arcs_le E.rows) (arcs_le E.cols),?_,bot.trans orig,top.trans orig,?_⟩
  · intro x hx
    rcases fence_incident E hs hx with ⟨y,edge⟩ | ⟨y,edge⟩
    · exact edge.elim (fun h ↦ Or.inl (arc_members H h).1) (fun h ↦ Or.inr (arc_members T h).1)
    · exact edge.elim (fun h ↦ Or.inl (arc_members H h).2) (fun h ↦ Or.inr (arc_members T h).2)
  · intro j
    obtain ⟨eb,et⟩ := ends j
    change _ = (C.paths _).finish at eb
    change _ = (C.paths _).start at et
    exact ⟨eb.trans (congrArg DirPath.finish (eq _)),et.trans (congrArg DirPath.start (eq _))⟩

/-- The parts before and after an inclusive hull, with the common end retained. -/
private theorem extensions {I P : DirPath D} (sub : I.IsSubpath P) :
    ∃ S Q : DirPath D, S.verts.IsSuffix P.verts ∧ S.start=I.finish ∧ S.finish=P.finish ∧
      Q.verts.IsPrefix P.verts ∧ Q.start=P.start ∧ Q.finish=I.start ∧
      S.verts.tail.Disjoint I.verts ∧ Q.verts.dropLast.Disjoint I.verts := by
  obtain ⟨a,b,eq⟩ := sub
  have snoc : I.verts.dropLast ++ [I.finish] = I.verts := List.dropLast_append_getLast _
  have cons : I.start :: I.verts.tail = I.verts := List.cons_head_tail _
  have hs : (I.finish :: b).IsSuffix P.verts := ⟨a++I.verts.dropLast,by
    simpa only [List.append_assoc,List.singleton_append] using
      (show a ++ (I.verts.dropLast ++ [I.finish]) ++ b = P.verts by rw [snoc,eq])⟩
  have hq : (a++[I.start]).IsPrefix P.verts := ⟨I.verts.tail++b,by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      (show a ++ (I.start :: I.verts.tail) ++ b = P.verts by rw [cons,eq])⟩
  let S : DirPath D := ⟨⟨I.finish::b,List.cons_ne_nil _ _,P.chain.infix hs.isInfix⟩,hs.isInfix.nodup P.nodup⟩
  let Q : DirPath D := ⟨⟨a++[I.start],by simp,P.chain.infix hq.isInfix⟩,hq.isInfix.nodup P.nodup⟩
  have nd := eq.symm ▸ P.nodup
  have h₁ := List.nodup_append'.mp (List.nodup_append'.mp (show (a++I.verts++b).Nodup from nd)).1
  have h₂ := (List.nodup_append'.mp (show (a++I.verts++b).Nodup from nd)).2.2
  refine ⟨S,Q,hs,rfl,?_,hq,?_,?_,?_,?_⟩
  · obtain ⟨pre,he⟩ := hs
    change (I.finish::b).getLast _ = P.verts.getLast _
    simp only [← he,List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  · obtain ⟨post,he⟩ := hq
    change (a++[I.start]).head _ = P.verts.head _
    simp only [← he,List.head_append_of_ne_nil (by simp : a++[I.start] ≠ [])]
  · simp [DirWalk.finish,Q]
  · exact fun _ hb hi ↦ h₂ (List.mem_append_right a hi) hb
  · simpa [Q] using h₁.2.2

private def join (A B : DirWalk D) (atEnd : A.finish=B.start) : DirWalk D where
  verts := A.verts ++ B.verts.tail
  nonempty := by simp [A.nonempty]
  chain := by
    have eq : A.verts.dropLast ++ [B.start] = A.verts :=
      atEnd ▸ List.dropLast_append_getLast A.nonempty
    have left : (A.verts.dropLast ++ [B.start]).IsChain D.Adj := by rw [eq]; exact A.chain
    have right : (B.start :: B.verts.tail).IsChain D.Adj := (List.cons_head_tail B.nonempty) ▸ B.chain
    have ch := (List.isChain_split.mpr ⟨left,right⟩ : (A.verts.dropLast ++ B.start :: B.verts.tail).IsChain D.Adj)
    rwa [show A.verts.dropLast ++ B.start :: B.verts.tail = A.verts ++ B.verts.tail by
      exact (List.append_assoc _ [B.start] B.verts.tail).symm.trans (congrArg (· ++ B.verts.tail) eq)] at ch

private theorem join_alt {A B : DirWalk D} (e : A.finish=B.start) :
    (join A B e).verts = A.verts.dropLast ++ B.verts := by
  have h : A.verts.dropLast ++ [A.finish] = A.verts := List.dropLast_append_getLast _
  calc
    _ = (A.verts.dropLast ++ [A.finish]) ++ B.verts.tail := congrArg (· ++ B.verts.tail) h.symm
    _ = _ := by rw [List.append_assoc,List.singleton_append,e,show B.start :: B.verts.tail = B.verts from List.cons_head_tail _]

private theorem join_start {A B : DirWalk D} (e : A.finish=B.start) : (join A B e).start=A.start := by
  simp only [DirWalk.start,join,List.head_append_of_ne_nil A.nonempty]

private theorem join_finish {A B : DirWalk D} (e : A.finish=B.start) : (join A B e).finish=B.finish := by
  unfold DirWalk.finish
  simp only [join_alt,List.getLast_append_of_ne_nil _ B.nonempty]

private theorem join_inner {A B : DirWalk D} (e : A.finish=B.start) {x}
    (h : x ∈ (join A B e).verts.tail.dropLast) : x ∈ A.verts.tail ∨ x ∈ B.verts.dropLast := by
  change x ∈ (A.verts ++ B.verts.tail).tail.dropLast at h
  rw [List.tail_append_of_ne_nil A.nonempty] at h
  cases hb : B.verts.tail with
  | nil =>
    rw [hb,List.append_nil] at h
    exact Or.inl (List.mem_of_mem_dropLast h)
  | cons z l =>
    rw [hb,List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at h
    apply (List.mem_append.mp h).imp_right
    intro m
    have eq : B.start :: z :: l = B.verts := hb ▸ List.cons_head_tail B.nonempty
    rw [← eq,List.dropLast_cons_cons]
    exact List.mem_cons_of_mem _ m

private theorem tail_pair {A : DirWalk D} {x} (h : x ∈ A.verts.tail) :
    x ∈ A.verts.tail.dropLast ∨ x=A.finish := by
  by_cases eq : x=A.finish
  · exact Or.inr eq
  · left
    have ne := List.ne_nil_of_mem h
    apply List.mem_dropLast_of_mem_of_ne_getLast h
    simpa only [List.getLast_tail,DirWalk.finish] using eq

private theorem init_pair {A : DirWalk D} {x} (h : x ∈ A.verts.dropLast) :
    x ∈ A.verts.tail.dropLast ∨ x=A.start := by
  by_cases eq : x=A.start
  · exact Or.inr eq
  · have split : A.start :: A.verts.tail = A.verts := List.cons_head_tail _
    cases ht : A.verts.tail with
    | nil => rw [ht] at split; rw [← split] at h; simp at h
    | cons y l =>
      rw [ht] at split
      rw [← split,List.dropLast_cons_cons] at h
      exact Or.inl (ht ▸ (List.mem_cons.mp h).resolve_left eq)

private theorem congestion_add [DecidableEq V] {n a b : ℕ} {U H K : Digraph V}
    {P : Fin n → DirWalk U} {Q : Fin n → DirWalk H} {W : Fin n → DirWalk K}
    (hp : CongestionAtMost P a) (hq : CongestionAtMost Q b)
    (mem : ∀ i x, x ∈ (W i).verts → x ∈ (P i).verts ∨ x ∈ (Q i).verts) :
    CongestionAtMost W (a+b) := by
  intro x
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i ↦ x ∈ (P i).verts) ∪
    (Finset.univ.filter fun i ↦ x ∈ (Q i).verts)) ?_).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (hp x) (hq x)))
  intro i hi
  simpa using mem i x (Finset.mem_filter.mp hi).2

private theorem congestion_join [DecidableEq V] {n a b : ℕ} {P Q : Fin n → DirWalk D}
    (e : ∀ i, (P i).finish=(Q i).start) (hp : CongestionAtMost P a) (hq : CongestionAtMost Q b) :
    CongestionAtMost (fun i ↦ join (P i) (Q i) (e i)) (a+b) :=
  congestion_add hp hq fun _ _ h ↦ (List.mem_append.mp h).imp_right List.mem_of_mem_tail

private theorem congestion_one [DecidableEq V] {n m : ℕ} {G : Digraph V}
    (L : Linkage D m) (f : Fin n ↪ Fin m) (P : Fin n → DirWalk G)
    (sub : ∀ i, (P i).verts ⊆ (L.paths (f i)).verts) : CongestionAtMost P 1 :=
  fun _ ↦ Finset.card_le_one_iff.mpr fun {_ _} hi hj ↦ f.injective
    (unique_row L (sub _ (Finset.mem_filter.mp hi).2) (sub _ (Finset.mem_filter.mp hj).2))

/-- Pair each chosen bottom to its reserved path and that path back to the equally
indexed top. The grouping at the reserved path keeps both endpoint cases valid
when either longitudinal extension has only one vertex. -/
private theorem route_returns [DecidableEq V] {G : Digraph V} {Z : Set V} {L H : Linkage D p}
    {T : Linkage D w} {M : Linkage D s} (E : AlternatingFence D (2*s) s) (bot top : Fin s ↪ Fin p)
    (hH : ∀ j, IsClip (H.paths j) (L.paths j) (contactHull (L.paths j) {x | T.UsesVertex x}))
    (sel : OrderedSelection L T M) (ends : ∀ i, (E.cols.paths i).finish = (H.paths (bot i)).finish ∧
      (E.cols.paths i).start = (H.paths (top i)).start)
    (ev : ∀ x, E.UsesVertex x → H.UsesVertex x ∨ T.UsesVertex x)
    (bandL : ∀ x, L.UsesVertex x → x ∈ Z) (bandT : ∀ x, T.UsesVertex x → x ∈ Z)
    (ld : L.arcGraph ≤ G) (md : M.arcGraph ≤ G) (leD : G ≤ D)
    (there : PairsOutside G Z s L M) (back : PairsOutside G Z s M L) :
    ∃ W : Fin s → DirWalk D, RoutedReturns G Z L M E bot top W ∧
      ∀ i x y, (W i).HasArc x y → G.Adj x y := by
  choose S Q hs hsb hse hq hqb hqe ds dq using fun j ↦ extensions (hH j).1
  let idS := Function.Embedding.refl (Fin s)
  obtain ⟨toM,ht,htc⟩ := there bot idS
  obtain ⟨fromM,hf,hfc⟩ := back idS top
  have clearM {x} (hx : M.UsesVertex x) : ¬ E.UsesVertex x := by
    intro h
    rcases ev x h with ⟨j,hj⟩ | hit
    · exact (sel.2.2 x hx).2 j (((hH j).2 x).mp hj).2
    · exact (sel.2.2 x hx).1 hit
  have inBand {x} (hx : E.UsesVertex x) : x ∈ Z := by
    rcases ev x hx with ⟨j,hj⟩ | hit
    · exact bandL x ⟨j,(hH j).1.sublist.subset hj⟩
    · exact bandT x hit
  have offHull {x j} (hx : x ∈ (L.paths j).verts) (out : x ∉ (H.paths j).verts) : ¬ E.UsesVertex x := by
    intro h
    rcases ev x h with ⟨l,hl⟩ | hit
    · obtain rfl := unique_row L hx ((hH l).1.sublist.subset hl)
      exact out hl
    · exact out (((hH j).2 x).mpr ⟨hx,hull_self hx hit⟩)
  let suffix (i : Fin s) := castWalk (S (bot i)).toDirWalk (G := G)
    (fun h ↦ ld (show L.arcGraph.Adj _ _ from ⟨bot i,carries_arc (hs _).isInfix h⟩))
  let pref (i : Fin s) := castWalk (Q (top i)).toDirWalk (G := G)
    (fun h ↦ ld (show L.arcGraph.Adj _ _ from ⟨top i,carries_arc (hq _).isInfix h⟩))
  let mid (i : Fin s) := castWalk (M.paths i).toDirWalk (G := G)
    (fun h ↦ md (show M.arcGraph.Adj _ _ from ⟨i,h⟩))
  have e₁ (i) : (suffix i).finish = (toM i).start := (hse _).trans (ht i).1.symm
  let X i := join (suffix i) (toM i) (e₁ i)
  have e₂ (i) : (X i).finish = (mid i).start := (join_finish _).trans (ht i).2.1
  let Y i := join (X i) (mid i) (e₂ i)
  have e₄ (i) : (fromM i).finish = (pref i).start := (hf i).2.1.trans (hqb _).symm
  let K i := join (fromM i) (pref i) (e₄ i)
  have e₃ (i) : (Y i).finish = (K i).start :=
    (join_finish _).trans ((hf i).1.symm.trans (join_start _).symm)
  let U i := join (Y i) (K i) (e₃ i)
  let W (i : Fin s) := castWalk (U i) (G := D) (fun h ↦ leD (arc_adj h))
  have start (i) : (W i).start = (E.cols.paths i).finish :=
    (join_start (e₃ i)).trans ((join_start (e₂ i)).trans ((join_start (e₁ i)).trans
      ((hsb _).trans (ends i).1.symm)))
  have finish (i) : (W i).finish = (E.cols.paths i).start :=
    (join_finish (e₃ i)).trans ((join_finish (e₄ i)).trans ((hqe _).trans (ends i).2.symm))
  have sc : CongestionAtMost suffix 1 :=
    congestion_one L bot suffix fun i ↦ (hs _).isInfix.sublist.subset
  have mc : CongestionAtMost mid 1 := congestion_one M idS mid fun i ↦ List.Subset.refl _
  have pc : CongestionAtMost pref 1 :=
    congestion_one L top pref fun i ↦ (hq _).isInfix.sublist.subset
  have exterior : ExteriorReturns E W := by
    refine ⟨fun i ↦ ⟨start i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i),
      finish i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,?_,?_,?_⟩
    · intro i j eq
      exact unique_row E.cols (finish_mem _) (((start i).symm.trans (eq.trans (start j))) ▸ finish_mem _)
    · intro i j eq
      exact unique_row E.cols (start_mem _) (((finish i).symm.trans (eq.trans (finish j))) ▸ start_mem _)
    · intro i x hx
      rcases join_inner (e₃ i) hx with hy | hk
      · change x ∈ ((X i).verts ++ (mid i).verts.tail).tail at hy
        rw [List.tail_append_of_ne_nil (X i).nonempty] at hy
        rcases List.mem_append.mp hy with hx | hm
        · change x ∈ ((suffix i).verts ++ (toM i).verts.tail).tail at hx
          rw [List.tail_append_of_ne_nil (suffix i).nonempty] at hx
          rcases List.mem_append.mp hx with h | h
          · exact offHull ((hs _).isInfix.sublist.subset (List.mem_of_mem_tail h)) (ds _ h)
          · rcases tail_pair (A := toM i) h with inner | eq
            · exact fun he ↦ (ht i).2.2 x inner (inBand he)
            · exact clearM ⟨i, (eq.trans (ht i).2.1) ▸ start_mem _⟩
        · exact clearM ⟨i,List.mem_of_mem_tail hm⟩
      · change x ∈ (join (fromM i) (pref i) (e₄ i)).verts.dropLast at hk
        rw [join_alt,List.dropLast_append_of_ne_nil (pref i).nonempty] at hk
        rcases List.mem_append.mp hk with h | h
        · rcases init_pair (A := fromM i) h with inner | eq
          · exact fun he ↦ (hf i).2.2 x inner (inBand he)
          · exact clearM ⟨i,(eq.trans (hf i).1) ▸ finish_mem _⟩
        · exact offHull ((hq _).isInfix.sublist.subset (List.mem_of_mem_dropLast h)) (dq _ h)
  refine ⟨W,⟨Equiv.refl _,fun i ↦ S (bot i),fun i ↦ Q (top i),toM,fromM,?_,⟨ht,htc⟩,
    ⟨hf,hfc⟩,sc,mc,pc,exterior,?_⟩,fun i _ _ h ↦ arc_adj (P := U i) h⟩
  · intro i
    refine ⟨hs _,(hsb _).trans (ends i).1.symm,hq _,(hqe _).trans (ends i).2.symm,?_⟩
    change (((suffix i).verts ++ (toM i).verts.tail) ++ (mid i).verts.tail) ++
      ((fromM i).verts ++ (pref i).verts.tail).tail = _
    rw [List.tail_append_of_ne_nil (fromM i).nonempty,← List.append_assoc]
    rfl
  · exact congestion_join e₃ (congestion_join e₂ (congestion_join e₁ sc htc) mc) (congestion_join e₄ hfc pc)

private theorem contracts_iso {W : Type*} {K : Digraph W} {X : Type u} {G : Digraph X}
    (c : ButterflyContractsTo K G) {Y : Type u} {H : Digraph Y} (e : G.Adj ≃r H.Adj) :
    ButterflyContractsTo K H := by
  induction c generalizing Y with
  | iso f => exact .iso (e.symm.trans f)
  | @step X G b rest ih =>
    let b' : ButterflyStep H := {
      tail := e b.tail
      head := e b.head
      distinct := e.injective.ne b.distinct
      arc := e.map_rel_iff.mpr b.arc
      degree := by
        rcases b.degree with hb | hb
        · left
          intro w hw
          obtain ⟨y,rfl⟩ := e.surjective w
          exact congrArg e (hb y (e.map_rel_iff.mp hw))
        · right
          intro w hw
          obtain ⟨y,rfl⟩ := e.surjective w
          exact congrArg e (hb y (e.map_rel_iff.mp hw)) }
    let f : {x // x ≠ b.tail} ≃ {y // y ≠ b'.tail} :=
      e.toEquiv.subtypeEquiv (fun _ ↦ e.injective.ne_iff.symm)
    apply ButterflyContractsTo.step b'
    apply ih (Y := {y // y ≠ b'.tail}) (H := b'.contract)
    refine ⟨f,?_⟩
    intro x y
    change (f x ≠ f y ∧ (H.Adj (e x.val) (e y.val) ∨
      (e x.val = e b.head ∧ H.Adj (e b.tail) (e y.val)) ∨
      (e y.val = e b.head ∧ H.Adj (e x.val) (e b.tail)))) ↔ _
    simp only [ne_eq, f.injective.eq_iff, e.injective.eq_iff, e.map_rel_iff]
    rfl

private theorem minor_embed {X Y : Type u} {W : Type*} {G : Digraph X} {H : Digraph Y}
    {K : Digraph W} (f : X ↪ Y) (arc : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    (m : HasButterflyMinor G K) : HasButterflyMinor H K := by
  classical
  obtain ⟨S,Q,sub,con⟩ := m
  let embed (x : S) := f x.val
  let eqv := Equiv.ofInjective embed (f.injective.comp Subtype.val_injective)
  let Q' : Digraph (Set.range embed) := ⟨fun x y ↦ Q.val.Adj (eqv.symm x) (eqv.symm y)⟩
  let tran : Q.val.Adj ≃r Q'.Adj := ⟨eqv,by intro x y; simp [Q']⟩
  refine ⟨_,⟨Q',fun x ↦ Q.property _⟩,?_, contracts_iso con tran⟩
  intro x y h
  obtain ⟨u,rfl⟩ := eqv.surjective x
  obtain ⟨v,rfl⟩ := eqv.surjective y
  exact arc (sub u v (tran.map_rel_iff.mp h))

private def fenceOn {G : Digraph V} {a c : ℕ} (E : AlternatingFence D a c) (sub : E.arcGraph ≤ G) :
    AlternatingFence G a c where
  rows := castLink E.rows (le_sup_left.trans sub)
  cols := castLink E.cols (le_sup_right.trans sub)
  contact i j := castPath (E.contact i j) (fun h ↦ sub (show E.arcGraph.Adj _ _ from
    Or.inl ⟨i,carries_arc (E.onRow i j) h⟩))
  onRow := E.onRow
  onCol := E.onCol
  allCommon := E.allCommon
  colOrder := E.colOrder
  rowOrder := E.rowOrder
  disjointEnds := E.disjointEnds

private theorem host_minor [DecidableEq V] {a c n k : ℕ} (F : AlternatingFence D a c) (R : Linkage D n)
    (E : AlternatingFence D (2*s) s) (hs : 2≤s) (W : Fin s → DirWalk D)
    (ea : E.arcGraph ≤ F.arcGraph ⊔ R.arcGraph)
    (wa : ∀ i x y, (W i).HasArc x y → (F.arcGraph ⊔ R.arcGraph).Adj x y)
    (outside : ExteriorReturns E W) (minor : HasButterflyMinor (E.withReturns W) (CylindricalGrid k)) :
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  let G := F.arcGraph ⊔ R.arcGraph
  let host (x : V) := F.UsesVertex x ∨ R.UsesVertex x
  have ends {x y} (edge : G.Adj x y) : host x ∧ host y := by
    rcases edge with (e | e) | e
    · have v := arc_members F.rows e
      exact ⟨Or.inl (Or.inl v.1),Or.inl (Or.inl v.2)⟩
    · have v := arc_members F.cols e
      exact ⟨Or.inl (Or.inr v.1),Or.inl (Or.inr v.2)⟩
    · have v := arc_members R e
      exact ⟨Or.inr v.1,Or.inr v.2⟩
  have mem {x} (h : E.UsesVertex x ∨ ∃ i, x ∈ (W i).verts) : host x := by
    have adj : (∃ y, G.Adj x y) ∨ (∃ y, G.Adj y x) := by
      rcases h with h | ⟨i,h⟩
      · exact fence_incident (fenceOn E ea) hs h
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (outside.1 i).1
        obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (outside.1 i).2
        have ne : (W i).finish ≠ (W i).start := fun e ↦ E.disjointEnds l j (hl.trans (e.trans hj.symm))
        have len := length_of_distinct (W i) (List.getLast_mem _) (List.head_mem _) ne
        exact incident (castWalk (W i) (G := G) (fun h ↦ wa i _ _ h)) len h
    rcases adj with ⟨_,e⟩ | ⟨_,e⟩
    · exact (ends e).1
    · exact (ends e).2
  let f : {x // E.UsesVertex x ∨ ∃ i, x ∈ (W i).verts} ↪ {x // host x} :=
    ⟨fun x ↦ ⟨x.val,mem x.property⟩,fun _ _ eq ↦ Subtype.ext (congrArg (fun v : {x // host x} ↦ v.val) eq)⟩
  apply minor_embed f _ minor
  rintro x y (h | ⟨i,h⟩)
  · exact ea h
  · exact wa i _ _ h

private theorem clips_sub {n m l : ℕ} {P : Linkage D n} {Q : Linkage D m} {K : Linkage D l}
    {Z : Set V} (sub : Subfamily P Q) (clip : ClipsFrom Q K Z) : ClipsFrom P K Z := by
  obtain ⟨e,he⟩ := sub
  obtain ⟨f,hf⟩ := clip
  exact ⟨e.trans f,fun i ↦ he i ▸ hf (e i)⟩

private theorem clip_data [DecidableEq V] {n m : ℕ} {P : Linkage D n} {Q : Linkage D m}
    {Z : Set V} (clip : ClipsFrom P Q Z) : P.arcGraph ≤ Q.arcGraph ∧ ∀ x, P.UsesVertex x → x∈Z := by
  obtain ⟨f,hf⟩ := clip
  exact ⟨fun _ _ ⟨i,h⟩ ↦ ⟨f i,carries_arc (hf i).1 h⟩,fun x ⟨i,h⟩ ↦ (((hf i).2 x).mp h).2⟩

private theorem pairs_sub [DecidableEq V] {a b c e : ℕ} {G : Digraph V} {Z : Set V}
    {A : Linkage D a} {B : Linkage D b} {P : Linkage D c} {Q : Linkage D e}
    (h : PairsOutside G Z s A B) (p : Subfamily P A) (q : Subfamily Q B) : PairsOutside G Z s P Q := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  intro u v
  obtain ⟨walks,hw,hc⟩ := h (u.trans f) (v.trans g)
  refine ⟨walks,fun i ↦ ?_,hc⟩
  rw [hf,hg]
  exact hw i

private abbrev NeedGrid (V : Type u) [DecidableEq V] (s p w : ℕ) :=
  ∀ (G : Digraph V) (P : Linkage G p) (Q : Linkage G w), GridRows.IsSegmentation P Q →
    GridRows.HasWholeRowGrid P Q (show 0<side s from Nat.mul_pos (by omega) (by omega))

private theorem close_ordered [Fintype V] [DecidableEq V] {a c n r k : ℕ} (hs : 2≤s)
    (close : ExteriorClosure.{u} k s) (hw : 0<w) (grid : NeedGrid V s p w)
    (F : AlternatingFence D a c) (R : Linkage D n) (U : Linkage D r) {Z : Set V}
    (host : U.arcGraph ≤ F.arcGraph ⊔ R.arcGraph)
    (L : Linkage D p) (T : Linkage D w) (M : Linkage D s) (sel : OrderedSelection L T M)
    (source : (ClipsFrom L F.cols Z ∧ ClipsFrom M U Z) ∨ (ClipsFrom L U Z ∧ ClipsFrom M F.cols Z))
    (ta : T.arcGraph ≤ F.arcGraph ⊔ U.arcGraph) (tv : ∀ x, T.UsesVertex x → x ∈ Z)
    (there : PairsOutside (F.arcGraph ⊔ U.arcGraph) Z s L M)
    (back : PairsOutside (F.arcGraph ⊔ U.arcGraph) Z s M L) :
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) ∧
    OrderedClosure (F.arcGraph ⊔ U.arcGraph) Z L T M k := by
  let G := F.arcGraph ⊔ U.arcGraph
  have fromCol : F.cols.arcGraph ≤ G := (le_sup_right : F.cols.arcGraph ≤ F.arcGraph).trans le_sup_left
  have data : (L.arcGraph ≤ G ∧ M.arcGraph ≤ G) ∧ ∀ x, L.UsesVertex x → x∈Z := by
    rcases source with ⟨l,m⟩ | ⟨l,m⟩
    · exact ⟨⟨(clip_data l).1.trans fromCol,(clip_data m).1.trans le_sup_right⟩,(clip_data l).2⟩
    · exact ⟨⟨(clip_data l).1.trans le_sup_right,(clip_data m).1.trans fromCol⟩,(clip_data l).2⟩
  obtain ⟨H,hh,E,ea,ev,bot,top,ends⟩ := smaller_fence hs hw sel grid
  have leD : G ≤ D := sup_le (sup_le (arcs_le F.rows) (arcs_le F.cols)) (arcs_le U)
  obtain ⟨W,route,wa⟩ := route_returns E bot top hh sel ends ev data.2 tv data.1.1 data.1.2 leD there back
  have bounds : ExteriorReturns E W ∧ CongestionAtMost W 9 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := route
    exact h
  obtain ⟨extW,cong⟩ := bounds
  have minor := close V D E W extW cong
  have hullsub : H.arcGraph ≤ L.arcGraph := fun _ _ ⟨i,h⟩ ↦ ⟨i,carries_arc (hh i).1 h⟩
  have inc : G ≤ F.arcGraph ⊔ R.arcGraph := sup_le le_sup_left host
  exact ⟨host_minor F R E hs W ((ea.trans (sup_le (hullsub.trans data.1.1) ta)).trans inc)
    (fun i x y h ↦ inc (wa i x y h)) extW minor,
    H,hh,E,ea,ev,bot,top,ends,W,route,minor⟩

private theorem closed_minor {a c n r k : ℕ} {F : AlternatingFence D a c} {R : Linkage D n}
    {U : Linkage D r} {box : BoxIndex} (closed : ClosedBox F R U k s box) :
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  obtain ⟨_,_,_,_,_,h⟩ := closed
  exact h

end GroupOptimization.LinkedFence

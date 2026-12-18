module

public import GroupOptimization.Statements.FenceTraversals
import GroupOptimization.Digraph.ResidualOrdering
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic

/-!
# An alternating fence inside the contact hulls and traversals

Take the inclusive hulls before selecting any traversals. In the graph recorded by
one traversal, choose many marked longitudinal paths with routes between successive
marks avoiding all the other marks. A common record across sufficiently many
traversals gives disjoint routes through the same marks in the same order.
Their contact intervals form a square rectangle. Half-open portions of its lines
assemble into staircase columns whose first and last pieces retain the hull ends.
-/

public section

namespace GroupOptimization.FenceTraversals

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure

universe u
variable {V : Type u} {D : Digraph V} {p w s d t : ℕ}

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

private theorem hull_self {P : DirPath D} {T : Set V} {x}
    (hx : x ∈ P.verts) (ht : x ∈ T) : x ∈ contactHull P T := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨i,i,i,le_rfl,le_rfl,ht,rfl,ht⟩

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

private theorem prior_of_sub [DecidableEq V] {P Q I J : DirPath D} (sub : Q.IsSubpath P)
    (ord : PrecedesOn P I J) : PrecedesOn Q I J := by
  intro i j hi hj
  have := ordered_pos ord (sub.sublist.subset (List.get_mem Q.verts i))
    (sub.sublist.subset (List.get_mem Q.verts j)) hi hj
  obtain ⟨o,offset,_⟩ := infix_offset sub
  change i.val < j.val
  simpa only [offset _ (List.get_mem ..),pos_get,Nat.add_lt_add_iff_left] using this

/-- Taking both extreme contacts on each path preserves every meeting and its order. -/
private theorem hulls [DecidableEq V] {L : Linkage D p} {C : Linkage D w}
    (hw : 0 < w) (sel : OrderedTraversals L C) :
    ∃ H : Linkage D p, IsContactHullFamily L C H ∧ OrderedTraversals H C := by
  let T := {v | C.UsesVertex v}
  have ex (j : Fin p) : ∃ Q : DirPath D, Q.IsSubpath (L.paths j) ∧
      ∀ x, x ∈ Q.verts ↔ x ∈ contactHull (L.paths j) T := by
    let P := L.paths j
    obtain ⟨v,hv,hc⟩ := sel.1 j ⟨0,hw⟩
    obtain ⟨a,b,ha,hb,bound⟩ := extremePositions P T ⟨v,hv,⟨⟨0,hw⟩,hc⟩⟩
    obtain ⟨Q,sub,_,_,mem⟩ := slice_exact P a b (bound b hb).1
    refine ⟨Q,sub,fun x ↦ (mem x).trans ⟨?_,?_⟩⟩
    · rintro ⟨hx,h₁,h₂⟩
      exact ⟨a,⟨pos P x,List.idxOf_lt_length_of_mem hx⟩,b,h₁,h₂,ha,lookup hx,hb⟩
    · rintro ⟨i,k,l,hi,hl,hit,rfl,hit'⟩
      rw [pos_get]
      exact ⟨List.get_mem ..,(bound i hit).1.trans hi,hl.trans (bound l hit').2⟩
  choose Q hQ using ex
  let H : Linkage D p := ⟨Q,fun i j hij v hi hj =>
    L.disjoint hij ((hQ i).1.sublist.subset hi) ((hQ j).1.sublist.subset hj)⟩
  refine ⟨H,hQ,?_,?_⟩
  · intro j i
    obtain ⟨x,hx,hit⟩ := sel.1 j i
    exact ⟨x,((hQ j).2 x).mpr (hull_self hx ⟨i,hit⟩),hit⟩
  · intro j i k hik
    exact prior_of_sub (hQ j).1 (sel.2 j i k hik)

/-- The two disjoint families of a rectangle meet in the same order along every
line. The vertical family will consist of whole longitudinal hulls. -/
private structure Square (D : Digraph V) (d : ℕ) where
  family : Bool → Linkage D d
  mark : Bool → Fin d → Fin d → DirPath D
  sub : ∀ o j k, (mark o j k).IsSubpath ((family o).paths j)
  swap : ∀ o j k, mark o j k = mark (!o) k j
  common : ∀ o j k x, x ∈ ((family o).paths j).verts → x ∈ ((family (!o)).paths k).verts →
    x ∈ (mark o j k).verts
  order : ∀ o j i k, i < k → PrecedesOn ((family o).paths j) (mark o j i) (mark o j k)

/-! ## A trace graph with many marked vertices

Record a transition only if its realizing traversal interval has no internal
longitudinal contact. First and last visits give an interval for every label.
Many disjoint intervals immediately give successive marks. Intervals with a
common point give paths to and from a common root. Thin these two path
families by pair Ramsey, or find all the required marks on one simple path.
-/

section Rectangle
variable {α : Type u} {D : Digraph α}

private def restrictL {p q : ℕ} (P : Linkage D p) (f : Fin q ↪ Fin p) : Linkage D q :=
  ⟨fun i => P.paths (f i), fun _ _ h => P.disjoint (f.injective.ne h)⟩

/-- Increasing parametrization of a fiber of the prescribed size. -/
private theorem fiber {β : Type*} [Fintype β] [Nonempty β] {m n : ℕ}
    (f : Fin n → β) (hn : Fintype.card β * m ≤ n) :
    ∃ e : Fin m ↪o Fin n, ∃ b, ∀ i, f (e i) = b := by
  classical
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n := m) (by simpa using hn)
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hb
  exact ⟨s.orderEmbOfFin hc, b, fun i => (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem hc i))).2⟩

private theorem sortFn {m : ℕ} {β : Type*} [LinearOrder β] (f : Fin m → β)
    (hf : Function.Injective f) : ∃ e : Equiv.Perm (Fin m), StrictMono (f ∘ e) := by
  classical
  let s := Finset.univ.image f
  have hc : s.card = m := by simp [s, Finset.card_image_of_injective _ hf]
  let e := s.orderIsoOfFin hc
  let g : Fin m ≃ s := Equiv.ofBijective (fun i => (⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : s))
    ⟨fun i j h => hf (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,rfl⟩⟩
  refine ⟨e.toEquiv.trans g.symm, ?_⟩
  have he (i) : f (g.symm (e i)) = (e i).val := congrArg Subtype.val (g.apply_symm_apply _)
  intro i j hij
  change f (g.symm (e i)) < f (g.symm (e j))
  rw [he,he]
  exact e.strictMono hij

private def Ordered {n c : ℕ} (A : Linkage D n) (C : Linkage D c) [DecidableEq α] :=
  ∀ r i j, i < j → ∀ x ∈ (A.paths r).verts, x ∈ (C.paths i).verts →
    ∀ y ∈ (A.paths r).verts, y ∈ (C.paths j).verts → pos (A.paths r) x < pos (A.paths r) y

private def Meets {n c : ℕ} (A : Linkage D n) (C : Linkage D c) :=
  ∀ r j, ∃ x ∈ (A.paths r).verts, x ∈ (C.paths j).verts

private def liftPath {G K : Digraph α} (h : G ≤ K) (P : DirPath G) : DirPath K :=
  ⟨⟨P.verts, P.nonempty, P.chain.imp (fun _ _ hab => h hab)⟩, P.nodup⟩

private theorem slice {G : Digraph α} (P : DirPath G) (a b : Fin P.verts.length) (hab : a ≤ b) :
    ∃ I : DirPath G, I.IsSubpath P ∧ I.start = P.verts.get a ∧ I.finish = P.verts.get b := by
  classical
  obtain ⟨I,h,hs,he,_⟩ := slice_exact P a b hab
  exact ⟨I,h,hs,he⟩

private theorem slice_vertices [DecidableEq α] {G : Digraph α} {I P : DirPath G}
    (h : I.IsSubpath P) {v} (hv : v ∈ I.verts) :
    v ∈ P.verts ∧ pos P I.start ≤ pos P v ∧ pos P v ≤ pos P I.finish := by
  obtain ⟨d,hd,_⟩ := infix_offset h
  rw [hd I.start (List.head_mem _), hd _ hv, hd I.finish (List.getLast_mem _), start_pos, finish_pos]
  have hx : pos I v < I.verts.length := List.idxOf_lt_length_of_mem hv
  exact ⟨h.sublist.subset hv, by omega, by omega⟩

private def Stops {n : ℕ} (G : Digraph (Fin n)) (s : Fin t → Fin n) : Prop :=
  ∀ i j : Fin t, i.val + 1 = j.val →
    ∃ P : DirPath G, P.start = s i ∧ P.finish = s j ∧
      ∀ k, s k ∈ P.verts → k = i ∨ k = j

/-- Each arc is realized by a column interval with no internal contact with the retained rows. -/
private def traceGraph {n : ℕ} (A : Linkage D n) (Q : DirPath D) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ a b : Fin Q.verts.length, a < b ∧ Q.verts.get a ∈ (A.paths i).verts ∧
    Q.verts.get b ∈ (A.paths j).verts ∧
    ∀ k, a < k → k < b → ¬ A.UsesVertex (Q.verts.get k)

private abbrev Reach {β : Type*} (G : Digraph β) := Relation.ReflTransGen G.Adj

private theorem reachable_path {β : Type*} {G : Digraph β} {a b : β} (h : Reach G a b) :
    ∃ P : DirPath G, P.start = a ∧ P.finish = b := by
  obtain ⟨l,hn,hc,hs,ht⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  have hw : WalkAvoiding G a b ∅ := ⟨⟨l,hn,hc⟩,hs,ht,by simp [DirWalk.Avoids]⟩
  obtain ⟨P,hP,hP',_⟩ := walkAvoiding_simple hw
  exact ⟨P,hP,hP'⟩

private theorem reach_along {β : Type*} {G : Digraph β} {m : ℕ} (f : Fin m → β)
    (edge : ∀ i j : Fin m, i.val + 1 = j.val → Reach G (f i) (f j))
    (i j : Fin m) (hij : i ≤ j) : Reach G (f i) (f j) := by
  obtain ⟨b,hb⟩ := j
  induction b with
  | zero =>
    have he : i = ⟨0,hb⟩ := Fin.ext (by simpa using (Nat.le_zero.mp hij))
    subst i; exact .refl
  | succ b ih =>
    rcases lt_or_eq_of_le hij with h | he
    · let k : Fin m := ⟨b,by omega⟩
      exact (ih k.isLt (show i ≤ k from Nat.le_of_lt_succ h)).trans (edge k _ rfl)
    · rw [he]

/-- Consecutive contacts in any column interval give a walk on its row labels. -/
private theorem trace_reach {n : ℕ} (A : Linkage D n) (Q : DirPath D)
    {a b : Fin Q.verts.length} {i j : Fin n} (ha : Q.verts.get a ∈ (A.paths i).verts)
    (hb : Q.verts.get b ∈ (A.paths j).verts) (hab : a ≤ b)
    (F : Fin n → Prop)
    (ok : ∀ k : Fin Q.verts.length, a ≤ k → k ≤ b →
      ∀ r, Q.verts.get k ∈ (A.paths r).verts → F r) :
    ∃ P : DirPath (traceGraph A Q), P.start = i ∧ P.finish = j ∧ ∀ v ∈ P.verts, F v := by
  classical
  let G : Digraph (Fin n) := ⟨fun i j => (traceGraph A Q).Adj i j ∧ F i ∧ F j⟩
  let T := Finset.univ.filter (fun k : Fin Q.verts.length => a ≤ k ∧ k ≤ b ∧ A.UsesVertex (Q.verts.get k))
  have mem {k} : k ∈ T ↔ a ≤ k ∧ k ≤ b ∧ A.UsesVertex (Q.verts.get k) := by simp [T]
  let e := T.orderEmbOfFin rfl
  have hm (k) := mem.mp (T.orderEmbOfFin_mem rfl k)
  choose label hit using fun k => (hm k).2.2
  have find (k : Fin Q.verts.length) (hk : k ∈ T) : ∃ z, e z = k := by
    exact (T.range_orderEmbOfFin rfl ▸ hk : k ∈ Set.range e)
  obtain ⟨ai,hai⟩ := find a (mem.mpr ⟨le_rfl,hab,i,ha⟩)
  obtain ⟨bi,hbi⟩ := find b (mem.mpr ⟨hab,le_rfl,j,hb⟩)
  have rel (x y : Fin T.card) (hxy : x.val + 1 = y.val) : Reach G (label x) (label y) := by
    by_cases he : label x = label y
    · rw [he]
    apply Relation.ReflTransGen.single
    refine ⟨⟨he,e x,e y,e.strictMono (show x.val < y.val by omega),hit x,hit y,?_⟩,
      ok _ (hm x).1 (hm x).2.1 _ (hit x), ok _ (hm y).1 (hm y).2.1 _ (hit y)⟩
    intro k h1 h2 hu
    obtain ⟨z,rfl⟩ := find k (mem.mpr ⟨(hm x).1.trans h1.le, h2.le.trans (hm y).2.1, hu⟩)
    have hx : x < z := e.lt_iff_lt.mp h1
    have hy : z < y := e.lt_iff_lt.mp h2
    omega
  have he₁ : label ai = i := unique_row A (hit ai) (hai ▸ ha)
  have he₂ : label bi = j := unique_row A (hit bi) (hbi ▸ hb)
  have rr := reach_along label rel ai bi (e.le_iff_le.mp (by simpa only [hai,hbi] using hab))
  rw [he₁,he₂] at rr
  obtain ⟨P,hs,ht⟩ := reachable_path rr
  let P' := liftPath (G := G) (K := traceGraph A Q) (fun _ _ h => h.1) P
  refine ⟨P',hs,ht,?_⟩
  exact P.chain.induction F _ (fun {_ _} h _ => h.2.2) (fun _ => show F P.start from hs ▸ ok a le_rfl hab i ha)

private def within {β : Type*} (G : Digraph β) (F : β → Prop) : Digraph β :=
  ⟨fun x y => G.Adj x y ∧ F x ∧ F y⟩

private theorem path_reach {β : Type*} {G : Digraph β} (P : DirPath G) :
    Reach G P.start P.finish := by
  have h := List.length_pos_iff.mpr P.nonempty
  let z : Fin P.verts.length := ⟨0,h⟩
  let l : Fin P.verts.length := ⟨P.verts.length-1, by omega⟩
  have edge (a b : Fin P.verts.length) (he : a.val+1=b.val) : Reach G (P.verts.get a) (P.verts.get b) := by
    obtain ⟨b,hb⟩ := b
    change a.val + 1 = b at he
    subst b
    exact .single (List.isChain_iff_getElem.mp P.chain a.val hb)
  simpa [z,l,DirWalk.start,DirWalk.finish,List.head_eq_getElem,List.getLast_eq_getElem] using
    reach_along P.verts.get edge z l (Nat.zero_le _)

private theorem path_within {β : Type*} {G : Digraph β} (P : DirPath G) (F : β → Prop)
    (hf : ∀ x ∈ P.verts, F x) : Reach (within G F) P.start P.finish := by
  let P' : DirPath (within G F) := ⟨⟨_, P.nonempty, P.chain.imp_of_mem_imp
    (fun x y hx hy h => ⟨h,hf x hx,hf y hy⟩)⟩, P.nodup⟩
  exact path_reach P'

private theorem path_of_within {β : Type*} {G : Digraph β} {F : β → Prop} {x y : β}
    (h : Reach (within G F) x y) (hx : F x) :
    ∃ P : DirPath G, P.start = x ∧ P.finish = y ∧ ∀ v ∈ P.verts, F v := by
  obtain ⟨P,hs,ht⟩ := reachable_path h
  refine ⟨liftPath (G := within G F) (K := G) (fun _ _ e => e.1) P, hs, ht, ?_⟩
  exact P.chain.induction F _ (fun {_ _} e _ => e.2.2) (fun _ => show F P.start from hs ▸ hx)

private theorem subreach [DecidableEq α] {G : Digraph α} (P : DirPath G) (F : α → Prop)
    {x y : α} (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hle : pos P x ≤ pos P y)
    (ok : ∀ v ∈ P.verts, pos P x ≤ pos P v → pos P v ≤ pos P y → F v) :
    Reach (within G F) x y := by
  obtain ⟨I,hi,hs,ht⟩ := slice P ⟨_,List.idxOf_lt_length_of_mem hx⟩ ⟨_,List.idxOf_lt_length_of_mem hy⟩ hle
  rw [lookup hx] at hs
  rw [lookup hy] at ht
  rw [← hs, ← ht]
  apply path_within
  intro v hv
  obtain ⟨hmem,hl,hr⟩ := slice_vertices hi hv
  exact ok v hmem (hs ▸ hl) (ht ▸ hr)

private def MarkedRoute {n : ℕ} (G : Digraph (Fin n)) (t : ℕ) : Prop :=
  ∃ s : Fin t ↪ Fin n, Stops G s

private theorem route_on_path {n m : ℕ} {G : Digraph (Fin n)} (P : DirPath G)
    (f : Fin m ↪ Fin n) (mem : ∀ i, f i ∈ P.verts) : MarkedRoute G m := by
  obtain ⟨e,sort⟩ := sortFn (fun i => pos P (f i))
    (fun i j h => f.injective (pos_inj (mem i) (mem j) h))
  let s := e.toEmbedding.trans f
  have order : StrictMono (fun i => pos P (s i)) := sort
  have hs (i) : s i ∈ P.verts := mem (e i)
  let z (i) : Fin P.verts.length := ⟨_,List.idxOf_lt_length_of_mem (hs i)⟩
  have hz (i) : P.verts.get (z i) = s i := lookup (hs i)
  refine ⟨s,?_⟩
  intro i j hij
  obtain ⟨Q,sub,first,last⟩ := slice P (z i) (z j) (order.monotone (show i ≤ j by omega))
  refine ⟨Q,first.trans (hz i),last.trans (hz j),?_⟩
  intro k hk
  obtain ⟨_,lo,hi⟩ := slice_vertices sub hk
  rw [first,hz] at lo
  rw [last,hz] at hi
  have := order.le_iff_le.mp lo
  have := order.le_iff_le.mp hi
  omega

private structure Contacts {n : ℕ} (A : Linkage D n) (Q : DirPath D) where
  first : Fin n → Fin Q.verts.length
  last : Fin n → Fin Q.verts.length
  atFirst : ∀ i, Q.verts.get (first i) ∈ (A.paths i).verts
  atLast : ∀ i, Q.verts.get (last i) ∈ (A.paths i).verts
  bounds : ∀ i k, Q.verts.get k ∈ (A.paths i).verts → first i ≤ k ∧ k ≤ last i

private noncomputable def contacts {n : ℕ} (A : Linkage D n) (Q : DirPath D)
    (meet : ∀ i, ∃ x ∈ (A.paths i).verts, x ∈ Q.verts) : Contacts A Q := by
  classical
  let S (i : Fin n) := Finset.univ.filter (fun k : Fin Q.verts.length => Q.verts.get k ∈ (A.paths i).verts)
  have mem (i k) : k ∈ S i ↔ Q.verts.get k ∈ (A.paths i).verts := by simp [S]
  have hn i : (S i).Nonempty := by
    obtain ⟨x,hx,hq⟩ := meet i
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨k,(mem ..).2 hx⟩
  exact ⟨fun i => (S i).min' (hn i),fun i => (S i).max' (hn i),
    fun i => (mem ..).1 (Finset.min'_mem ..),fun i => (mem ..).1 (Finset.max'_mem ..),
    fun i _ h => ⟨Finset.min'_le _ _ ((mem ..).2 h), Finset.le_max' _ _ ((mem ..).2 h)⟩⟩

/-! ## Realizing the common record

A band uses only one group of retained traversals and the longitudinal
intervals between its contacts. Between two successive marks, realize each
trace arc on its own traversal and join on the intermediate longitudinal
paths. Trim the ends to keep each bridge interior off every mark.
-/

section Bands

variable [DecidableEq α] {n c w : ℕ} (A : Linkage D n) (C : Linkage D c)

private def spanOn (e : Fin w → Fin c) (r : Fin n) (v : α) : Prop :=
  ∃ a b x y, x ∈ (A.paths r).verts ∧ x ∈ (C.paths (e a)).verts ∧
    y ∈ (A.paths r).verts ∧ y ∈ (C.paths (e b)).verts ∧
    pos (A.paths r) x ≤ pos (A.paths r) v ∧ pos (A.paths r) v ≤ pos (A.paths r) y

private def band (e : Fin w → Fin c) (v : α) : Prop :=
  (∃ k, v ∈ (C.paths (e k)).verts) ∨ ∃ r, v ∈ (A.paths r).verts ∧ spanOn A C e r v

private theorem span_of_band {e : Fin w → Fin c} {r v}
    (hr : v ∈ (A.paths r).verts) (hb : band A C e v) : spanOn A C e r v := by
  rcases hb with ⟨k,hk⟩ | ⟨l,hl,h⟩
  · exact ⟨k,k,v,v,hr,hk,hr,hk,le_rfl,le_rfl⟩
  · exact unique_row A hl hr ▸ h

private theorem bands_ordered {w' : ℕ} (ho : Ordered A C) {e : Fin w → Fin c} {f : Fin w' → Fin c}
    (hef : ∀ i j, e i < f j) {r x y} (hx : x ∈ (A.paths r).verts) (he : band A C e x)
    (hy : y ∈ (A.paths r).verts) (hf : band A C f y) : pos (A.paths r) x < pos (A.paths r) y := by
  obtain ⟨_,b,_,z,_,_,hz,hz',_,h₁⟩ := span_of_band A C hx he
  obtain ⟨a,_,v,_,hv,hv',_,_,h₂,_⟩ := span_of_band A C hy hf
  exact lt_of_le_of_lt h₁ ((ho _ _ _ (hef b a) _ hz hz' _ hv hv').trans_le h₂)

private theorem bands_disjoint {w' : ℕ} (ho : Ordered A C) {e : Fin w → Fin c} {f : Fin w' → Fin c}
    (hef : ∀ i j, e i < f j) {v} (he : band A C e v) (hf : band A C f v) : False := by
  by_cases h : A.UsesVertex v
  · obtain ⟨r,hr⟩ := h
    exact (lt_irrefl _) (bands_ordered A C ho hef hr he hr hf)
  rcases he with ⟨k,hk⟩ | ⟨r,hr,_⟩
  · rcases hf with ⟨p,hp⟩ | ⟨r,hr,_⟩
    · exact (hef k p).ne (unique_row C hk hp)
    · exact h ⟨r,hr⟩
  · exact h ⟨r,hr⟩

private def inUnion {q : ℕ} (L : Linkage D q) {U : Digraph α} (leU : L.arcGraph ≤ U) (r : Fin q) :
    DirPath U := by
  let P := L.paths r
  exact ⟨⟨P.verts,P.nonempty,List.isChain_iff_getElem.mpr (fun k hk => leU ⟨r,at_arc P.toDirWalk k hk⟩)⟩,P.nodup⟩

/-- Simulate a simple trace path in a band. Even column positions hold the contact
vertices. An intervening odd column realizes each trace arc. -/
private theorem bridge_walk (ho : Ordered A C) (meet : Meets A C)
    {G : Digraph (Fin n)} (s : Fin t ↪ Fin n) {i j : Fin t} (P : DirPath G)
    (hs : P.start = s i) (ht : P.finish = s j)
    (only : ∀ k, s k ∈ P.verts → k = i ∨ k = j)
    (e : Fin (2*n+1) ↪o Fin c) (arcs : ∀ z, G ≤ traceGraph A (C.paths (e z))) :
    ∃ W : DirPath (A.arcGraph ⊔ C.arcGraph),
      W.start ∈ (A.paths (s i)).verts ∧ W.finish ∈ (A.paths (s j)).verts ∧
      ∀ v ∈ W.verts, band A C e v ∧ ∀ k, v ∈ (A.paths (s k)).verts → k = i ∨ k = j := by
  classical
  let U := A.arcGraph ⊔ C.arcGraph
  let F (x : α) := band A C e x ∧ ∀ k, x ∈ (A.paths (s k)).verts → k = i ∨ k = j
  have plen : P.verts.length ≤ n := by
    simpa [List.toFinset_card_of_nodup P.nodup] using
      (Finset.card_le_univ P.verts.toFinset)
  let col (a : Fin P.verts.length) : Fin (2*n+1) := ⟨2*a.val,by omega⟩
  choose pt ha hc using fun a => meet (P.verts.get a) (e (col a))
  have allowed {r x} (hr : r ∈ P.verts) (hx : x ∈ (A.paths r).verts) :
      ∀ k, x ∈ (A.paths (s k)).verts → k = i ∨ k = j := by
    intro k hk
    exact only k ((unique_row A hk hx) ▸ hr)
  have edge (a b : Fin P.verts.length) (hab : a.val+1=b.val) :
      Reach (within U F) (pt a) (pt b) := by
    let r := P.verts.get a
    let r' := P.verts.get b
    let mid : Fin (2*n+1) := ⟨2*a.val+1,by omega⟩
    have h₁ : col a < mid := show 2*a.val < 2*a.val+1 by omega
    have h₂ : mid < col b := show 2*a.val+1 < 2*b.val by omega
    have rel : G.Adj r r' := by
      obtain ⟨b,hb⟩ := b
      change a.val+1=b at hab
      subst b
      exact List.isChain_iff_getElem.mp P.chain a.val hb
    obtain ⟨_,p,q,hpq,hp,hq,clear⟩ := arcs mid rel
    let Q := C.paths (e mid)
    let x := Q.verts.get p
    let y := Q.verts.get q
    have rowleg {r : Fin n} (hr : r ∈ P.verts) {a b : Fin (2*n+1)} (hh : a < b)
        {x y : α} (hx : x ∈ (A.paths r).verts) (hx' : x ∈ (C.paths (e a)).verts)
        (hy : y ∈ (A.paths r).verts) (hy' : y ∈ (C.paths (e b)).verts) :
        Reach (within U F) x y := by
      let R := inUnion A (U := U) le_sup_left r
      have hxy := ho r _ _ (e.strictMono hh) _ hx hx' _ hy hy'
      apply subreach R F hx hy hxy.le
      exact fun v hv hl hu => ⟨Or.inr ⟨r,hv,a,b,x,y,hx,hx',hy,hy',hl,hu⟩,allowed hr hv⟩
    have first : Reach (within U F) (pt a) x :=
      rowleg (List.get_mem _ a) h₁ (ha a) (hc a) hp (List.get_mem _ p)
    have last : Reach (within U F) y (pt b) :=
      rowleg (List.get_mem _ b) h₂ hq (List.get_mem _ q) (ha b) (hc b)
    refine first.trans (Relation.ReflTransGen.trans ?_ last)
    let R := inUnion C (U := U) le_sup_right (e mid)
    have ex : pos R x = p := pos_get Q p
    have ey : pos R y = q := pos_get Q q
    apply subreach R F (List.get_mem _ p) (List.get_mem _ q) (by rw [ex,ey]; exact hpq.le)
    intro v hv hl hu
    refine ⟨Or.inl ⟨mid,hv⟩, ?_⟩
    let z : Fin Q.verts.length := ⟨pos R v,List.idxOf_lt_length_of_mem hv⟩
    have ez : Q.verts.get z = v := lookup (P := R) hv
    rw [ex] at hl
    rw [ey] at hu
    rcases eq_or_lt_of_le (show p ≤ z from hl) with h | h
    · exact (show x = v from (congrArg Q.verts.get h).trans ez) ▸ allowed (List.get_mem _ a) hp
    rcases eq_or_lt_of_le (show z ≤ q from hu) with h' | h'
    · exact (show y = v from (congrArg Q.verts.get h'.symm).trans ez) ▸ allowed (List.get_mem _ b) hq
    · exact fun k hk => (clear z h h' ⟨s k,ez ▸ hk⟩).elim
  have hpos := List.length_pos_iff.mpr P.nonempty
  let a : Fin P.verts.length := ⟨0,hpos⟩
  let b : Fin P.verts.length := ⟨P.verts.length-1,by omega⟩
  have hs' : P.verts.get a = s i := by simpa [a,DirWalk.start,List.head_eq_getElem] using hs
  have ht' : P.verts.get b = s j := by simpa [b,DirWalk.finish,List.getLast_eq_getElem] using ht
  obtain ⟨W,hw,hz,hF⟩ := path_of_within (reach_along pt edge a b (Nat.zero_le _))
    (show F (pt a) from ⟨Or.inl ⟨_,hc a⟩,allowed (List.get_mem _ a) (ha a)⟩)
  exact ⟨W,hw ▸ hs' ▸ ha a,hz ▸ ht' ▸ ha b,hF⟩

end Bands

private structure Crossing (α : Type u) where
  src : α
  mid : List α
  dst : α

private structure Good {t : ℕ} (U : Digraph α) (H : Linkage D t) (r : Fin t)
    (B : α → Prop) (g : Crossing α) : Prop where
  hit : g.dst ∈ (H.paths r).verts
  inside : B g.dst
  nodup : g.mid.Nodup
  clear : ∀ v ∈ g.mid, ¬ H.UsesVertex v
  middle : ∀ v ∈ g.mid, B v
  chain : (g.mid ++ [g.dst]).IsChain U.Adj

private theorem split_ends {U : Digraph α} (P : DirPath U) (hne : P.start ≠ P.finish) :
    ∃ mid, P.verts = P.start :: (mid ++ [P.finish]) := by
  cases h : P.verts with
  | nil => exact (P.nonempty h).elim
  | cons x l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨q,y,rfl⟩
    · exact (hne (by simp [DirWalk.start,DirWalk.finish,h])).elim
    · exact ⟨q,by simp [DirWalk.start,DirWalk.finish,h,List.concat_eq_append]⟩

/-- Trim a bridge meeting only its two terminal rows so its interior misses both. -/
private theorem clean_bridge [DecidableEq α] {U : Digraph α} {H : Linkage D t} {i j : Fin t}
    (hne : i ≠ j) (B : α → Prop) (W : DirPath U)
    (hs : W.start ∈ (H.paths i).verts) (ht : W.finish ∈ (H.paths j).verts)
    (hb : ∀ v ∈ W.verts, B v ∧ ∀ k, v ∈ (H.paths k).verts → k = i ∨ k = j) :
    ∃ g, Good U H j B g ∧ g.src ∈ (H.paths i).verts ∧ B g.src ∧
      (g.src :: (g.mid ++ [g.dst])).IsChain U.Adj := by
  classical
  let S := Finset.univ.filter (fun z : Fin W.verts.length => W.verts.get z ∈ (H.paths j).verts)
  let first : Fin W.verts.length := ⟨0,List.length_pos_iff.mpr W.nonempty⟩
  have hfirst : W.verts.get first ∈ (H.paths i).verts := by simpa [first,DirWalk.start,List.head_eq_getElem] using hs
  have ne : S.Nonempty := by
    have hf : W.finish ∈ W.verts := List.getLast_mem _
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hf
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk ▸ ht⟩⟩
  let b := S.min' ne
  have hb' := (Finset.mem_filter.mp (S.min'_mem ne)).2
  let T := Finset.univ.filter (fun z : Fin W.verts.length => z ≤ b ∧ W.verts.get z ∈ (H.paths i).verts)
  have ne' : T.Nonempty := ⟨first,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,hfirst⟩⟩
  let a := T.max' ne'
  obtain ⟨hab,ha⟩ := (Finset.mem_filter.mp (T.max'_mem ne')).2
  have hh : W.verts.get a ≠ W.verts.get b := fun he => hne (unique_row H ha (he ▸ hb'))
  obtain ⟨P,sub,ps,pe⟩ := slice W a b hab
  obtain ⟨l,hl⟩ := split_ends P (by rwa [ps,pe])
  let g : Crossing α := ⟨P.start,l,P.finish⟩
  have nd : (P.start :: (l ++ [P.finish])).Nodup := hl ▸ P.nodup
  have nd' := List.nodup_append'.mp (List.nodup_cons.mp nd).2
  have mem {v} (hv : v ∈ l) : v ∈ P.verts := hl ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  have Bmem {v} (hv : v ∈ P.verts) : B v := (hb _ (sub.sublist.subset hv)).1
  have ch : (g.src :: (g.mid ++ [g.dst])).IsChain U.Adj := hl ▸ P.chain
  refine ⟨g,⟨(show P.finish ∈ _ from pe ▸ hb'),Bmem (List.getLast_mem _),nd'.1,?_,fun _ hv => Bmem (mem hv),ch.tail⟩,
    (show P.start ∈ _ from ps ▸ ha),Bmem (List.head_mem _),ch⟩
  intro v hv ⟨k,hk⟩
  obtain ⟨hw,hleft,hright⟩ := slice_vertices sub (mem hv)
  let z : Fin W.verts.length := ⟨pos W v,List.idxOf_lt_length_of_mem hw⟩
  have ez : W.verts.get z = v := lookup hw
  have h₁ : a < z := by
    rw [ps,pos_get] at hleft
    refine lt_of_le_of_ne hleft (fun he => ?_)
    have ve : P.start = v := ps.trans ((congrArg W.verts.get he).trans ez)
    exact (List.nodup_cons.mp nd).1 (ve ▸ List.mem_append_left _ hv)
  have h₂ : z < b := by
    rw [pe,pos_get] at hright
    refine lt_of_le_of_ne hright (fun he => ?_)
    have ve : v = P.finish := ez.symm.trans ((congrArg W.verts.get he).trans pe.symm)
    exact nd'.2.2 hv (by simp [ve])
  rcases (hb v hw).2 k hk with rfl | rfl
  · exact h₁.not_ge (Finset.le_max' T z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂.le,ez ▸ hk⟩))
  · exact h₂.not_ge (Finset.min'_le S z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ez ▸ hk⟩))

private theorem glue_segment {U : Digraph α} (I : DirPath U) (l : List α)
    (h : (l ++ [I.start]).IsChain U.Adj) : (l ++ I.verts).IsChain U.Adj := by
  have he : I.start :: I.verts.tail = I.verts := List.cons_head_tail I.nonempty
  exact he ▸ List.isChain_split.mpr ⟨h,he ▸ I.chain⟩

private theorem chunk_head {U : Digraph α} (I : DirPath U) (l : List α) :
    (l ++ I.verts).head? = (l ++ [I.start]).head? := by
  cases l with
  | nil => exact List.head?_eq_some_head _
  | cons => rfl

/-- The outer bands supply endpoints. Interior bands supply the bridges. -/
private theorem crossing_pieces [DecidableEq α] {n c : ℕ} (ht : 0 < t)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (s : Fin t ↪ Fin n) (G : Digraph (Fin n)) (route : Stops G s)
    (e : Fin (t+1) → Fin (2*n+1) ↪o Fin c)
    (arcs : ∀ k z, G ≤ traceGraph A (C.paths (e k z))) :
    ∀ r : Fin (t+1), ∃ g : Crossing α,
      (∀ i : Fin t, i.val = r.val →
        Good (A.arcGraph ⊔ C.arcGraph) (restrictL A s) i (band A C (e r)) g) ∧
      (∀ i : Fin t, i.val+1 = r.val → g.src ∈ (A.paths (s i)).verts ∧ band A C (e r) g.src) ∧
      (0 < r.val → r.val < t → (g.src :: (g.mid ++ [g.dst])).IsChain (A.arcGraph ⊔ C.arcGraph).Adj) := by
  let U := A.arcGraph ⊔ C.arcGraph
  intro r
  by_cases h0 : r.val = 0
  · obtain rfl : r = 0 := Fin.ext h0
    let i : Fin t := ⟨0,ht⟩
    obtain ⟨x,hx,hc⟩ := meet (s i) (e 0 0)
    let g : Crossing α := ⟨x,[],x⟩
    have hg : Good U (restrictL A s) i (band A C (e 0)) g :=
      ⟨hx,Or.inl ⟨0,hc⟩,by simp [g],by simp [g],by simp [g],by simp [g]⟩
    exact ⟨g,fun k he => (show k = i from Fin.ext he) ▸ hg,
      fun k he => by simp at he,fun h => (Nat.not_lt_zero _ h).elim⟩
  by_cases hr : r.val < t
  · let i : Fin t := ⟨r.val-1,by omega⟩
    let j : Fin t := ⟨r.val,hr⟩
    have hij : i.val+1 = j.val := by dsimp [i,j]; omega
    obtain ⟨P,hs,ht',hP⟩ := route i j hij
    obtain ⟨W,hw,hz,hW⟩ := bridge_walk A C ho meet s P hs ht' hP (e r) (arcs r)
    obtain ⟨g,hg,hx,hb,hf⟩ := clean_bridge (H := restrictL A s) (i := i) (j := j)
      (by intro he; have := congrArg Fin.val he; omega) (band A C (e r)) W hw hz hW
    refine ⟨g,fun k he => (show k = j from Fin.ext he) ▸ hg,?_,fun _ _ => hf⟩
    intro k he
    exact (show k = i from Fin.ext (by dsimp [i]; omega)) ▸ ⟨hx,hb⟩
  · let i : Fin t := ⟨r.val-1,by omega⟩
    obtain ⟨x,hx,hx'⟩ := meet (s i) (e r 0)
    refine ⟨⟨x,[],x⟩,fun k he => (hr (he ▸ k.isLt)).elim,?_,
      fun _ hh => (hr hh).elim⟩
    intro k he
    obtain rfl : k = i := Fin.ext (by dsimp [i]; omega)
    exact ⟨hx,Or.inl ⟨0,hx'⟩⟩

private def HasRectangle {n : ℕ} (A : Linkage D n) (t : ℕ) : Prop :=
  ∃ S : Square D t, ∃ pick : Fin t ↪ Fin n, ∀ i, (S.family true).paths i = A.paths (pick i)

/-- One new transverse path per group of traversals. On a selected
longitudinal path its contact is the inclusive segment between bridges. -/
private theorem build_grid [DecidableEq α] {n c : ℕ} (ht : 0 < t)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (s : Fin t ↪ Fin n) (G : Digraph (Fin n)) (route : Stops G s)
    (e : Fin t → Fin (t+1) → Fin (2*n+1) ↪o Fin c)
    (sep : ∀ j k r l, j < k ∨ (j = k ∧ r < l) → ∀ a b, e j r a < e k l b)
    (arcs : ∀ j k z, G ≤ traceGraph A (C.paths (e j k z))) :
    HasRectangle A t := by
  classical
  let U := A.arcGraph ⊔ C.arcGraph
  have leD : U ≤ D := sup_le (arcs_le A) (arcs_le C)
  let H := restrictL A s
  choose g good foot step using fun j => crossing_pieces ht A C ho meet s G route (e j) (arcs j)
  let pre (j i : Fin t) := g j i.castSucc
  let post (j i : Fin t) := g j i.succ
  have hg (j i : Fin t) := good j i.castSucc i rfl
  have hf (j i : Fin t) := foot j i.succ i rfl
  let row (i : Fin t) := inUnion A (U := U) le_sup_left (s i)
  have ends_lt (j i : Fin t) : pos (row i) (pre j i).dst < pos (row i) (post j i).src :=
    bands_ordered A C ho (sep j j i.castSucc i.succ (Or.inr ⟨rfl,Nat.lt_succ_self _⟩))
      (hg j i).hit (hg j i).inside (hf j i).1 (hf j i).2
  have segment (i j : Fin t) : ∃ I : DirPath U, I.IsSubpath (row i) ∧
      I.start = (pre j i).dst ∧ I.finish = (post j i).src := by
    have x : (pre j i).dst ∈ (row i).verts := (hg j i).hit
    have y : (post j i).src ∈ (row i).verts := (hf j i).1
    obtain ⟨I,hi,hs,he⟩ := slice (row i) ⟨_,List.idxOf_lt_length_of_mem x⟩
      ⟨_,List.idxOf_lt_length_of_mem y⟩ (ends_lt j i).le
    exact ⟨I,hi,hs.trans (lookup x),he.trans (lookup y)⟩
  choose I hI hstart hend using segment
  have hrow {i j : Fin t} {v : α} (hv : v ∈ (I i j).verts) : v ∈ (H.paths i).verts :=
    (hI i j).sublist.subset hv
  have leftRight {i j k : Fin t} (h : j < k) {x y : α} (hx : x ∈ (I i j).verts)
      (hy : y ∈ (I i k).verts) : pos (H.paths i) x < pos (H.paths i) y := by
    obtain ⟨_,_,h₁⟩ := slice_vertices (hI i j) hx
    obtain ⟨_,h₂,_⟩ := slice_vertices (hI i k) hy
    rw [hend] at h₁
    rw [hstart] at h₂
    have h₃ := bands_ordered A C ho (sep j k i.succ i.castSucc (Or.inl h))
      (hf j i).1 (hf j i).2 (hg k i).hit (hg k i).inside
    exact lt_of_le_of_lt h₁ (h₃.trans_le h₂)
  let chunk (j i : Fin t) := (pre j i).mid ++ (I i j).verts
  have hne (j i) : chunk j i ≠ [] := by simp [chunk,(I i j).nonempty]
  have hnd (j i) : (chunk j i).Nodup :=
    List.nodup_append'.mpr ⟨(hg j i).nodup,(I i j).nodup,
      fun _ hx hy => (hg j i).clear _ hx ⟨i,hrow hy⟩⟩
  have disj {j k i r : Fin t} (h : j < k ∨ (j = k ∧ i < r)) : (chunk j i).Disjoint (chunk k r) := by
    intro v hx hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact bands_disjoint A C ho (sep j k i.castSucc r.castSucc
        (h.imp_right fun h' => ⟨h'.1,h'.2⟩)) ((hg j i).middle _ hx) ((hg k r).middle _ hy)
    · exact (hg j i).clear _ hx ⟨r,hrow hy⟩
    · exact (hg k r).clear _ hy ⟨i,hrow hx⟩
    · obtain rfl := unique_row H (hrow hx) (hrow hy)
      rcases h with h | ⟨_,h⟩
      · exact (lt_irrefl _) (leftRight h hx hy)
      · exact (lt_irrefl _ h)
  let L (j : Fin t) := List.ofFn (chunk j)
  have nd (j) : (L j).flatten.Nodup := by
    rw [List.nodup_flatten]
    exact ⟨fun l hl => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hnd j i,
      List.pairwise_ofFn.mpr fun _ _ hij => disj (Or.inr ⟨rfl,hij⟩)⟩
  have memL (j i) : chunk j i ∈ L j := List.mem_ofFn.mpr ⟨i,rfl⟩
  have non (j) : (L j).flatten ≠ [] :=
    List.flatten_ne_nil_iff.mpr ⟨_,memL j ⟨0,ht⟩,hne j ⟨0,ht⟩⟩
  have piece_chain (j i) : (chunk j i).IsChain U.Adj := by
    apply glue_segment
    simpa only [hstart] using (hg j i).chain
  have across (j : Fin t) (i r : Fin t) (hir : i.val+1=r.val) :
      ∀ x ∈ (chunk j i).getLast?, ∀ y ∈ (chunk j r).head?, U.Adj x y := by
    have eq : i.succ = r.castSucc := Fin.ext hir
    have stop : (chunk j i).getLast? = some (post j i).src := by
      dsimp only [chunk]
      rw [List.getLast?_append_of_ne_nil _ (I i j).nonempty,
        List.getLast?_eq_some_getLast (I i j).nonempty]
      exact congrArg some (hend i j)
    have startEq : (chunk j r).head? = ((pre j r).mid ++ [(pre j r).dst]).head? := by
      dsimp only [chunk]
      rw [chunk_head,hstart]
    intro x hx y hy
    obtain rfl : (post j i).src = x := by simpa only [stop,Option.mem_some_iff] using hx
    rw [startEq] at hy
    have ch := step j r.castSucc (show 0 < r.val by omega) r.isLt
    simpa only [post,eq] using (List.isChain_cons.mp ch).1 y hy
  have chain (j : Fin t) : (L j).flatten.IsChain U.Adj := by
    apply (List.isChain_flatten (fun h => by
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show [] ∈ L j from h)
      exact hne j i hi)).mpr
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact piece_chain j i
    · apply List.isChain_iff_getElem.mpr
      intro a ha
      have hb : a+1 < t := by simpa only [L,List.length_ofFn] using ha
      simpa only [L,List.getElem_ofFn] using across j ⟨a,by omega⟩ ⟨a+1,hb⟩ rfl
  let W (j : Fin t) : DirPath U := ⟨⟨(L j).flatten, non j,chain j⟩,nd j⟩
  let V : Linkage D t := ⟨fun j => liftPath leD (W j), by
    intro j k hjk v hv hw
    obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hv
    obtain ⟨q,hq,hy⟩ := List.mem_flatten.mp hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hq
    rcases lt_or_gt_of_ne hjk with h | h
    · exact disj (Or.inl h) hx hy
    · exact disj (Or.inl h) hy hx⟩
  have subV (i j) : (I i j).IsSubpath (V.paths j) :=
    ((List.suffix_append _ _).isInfix : (I i j).verts <:+: chunk j i).trans (chunk_sub _ (memL j i))
  have shared (i j) (v : α) (hv : v ∈ (H.paths i).verts) (hV : v ∈ (V.paths j).verts) :
      v ∈ (I i j).verts := by
    obtain ⟨l,hl,hv'⟩ := List.mem_flatten.mp hV
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
    rcases List.mem_append.mp hv' with hx | hx
    · exact ((hg j k).clear _ hx ⟨i,hv⟩).elim
    · exact unique_row H (hrow hx) hv ▸ hx
  have up (j i k) (hik : i < k) :
      PrecedesOn (V.paths j) (liftPath leD (I i j)) (liftPath leD (I k j)) := by
    intro a b ha hb
    have mem (r : Fin t) (u : α) (hu : u ∈ (I r j).verts) : u ∈ chunk j r := List.mem_append_right _ hu
    have hlen : (L j).length = t := List.length_ofFn
    have hs := chunk_pos (L j) (nd j) i.val k.val (by rw [hlen]; exact i.isLt)
      (by rw [hlen]; exact k.isLt) hik (by simpa only [L,List.getElem_ofFn] using mem i _ ha)
      (by simpa only [L,List.getElem_ofFn] using mem k _ hb)
    change pos (V.paths j) ((V.paths j).verts.get a) < pos (V.paths j) ((V.paths j).verts.get b) at hs
    change a.val < b.val
    simpa only [pos_get] using hs
  have right (i j k) (hjk : j < k) :
      PrecedesOn (H.paths i) (liftPath leD (I i j)) (liftPath leD (I i k)) := by
    intro a b ha hb
    change a.val < b.val
    simpa only [pos_get] using leftRight hjk ha hb
  let board : Square D t := {
    family := fun o => if o then H else V
    mark := fun o j k => if o then liftPath leD (I j k) else liftPath leD (I k j)
    sub := by intro o j k; cases o; exact subV k j; exact hI j k
    swap := by intro o j k; cases o <;> rfl
    common := by
      intro o j k v hx hy
      cases o
      · exact shared k j v hy hx
      · exact shared j k v hx hy
    order := by intro o j i k h; cases o; exact up j i k h; exact right j i k h }
  exact ⟨board,s,fun _ => rfl⟩

/-- A consecutive block of a finite ordinal, in increasing order. -/
private def block {p q : ℕ} (j : Fin p) : Fin q ↪o Fin (p*q) :=
  OrderEmbedding.ofStrictMono (fun i : Fin q => (⟨j.val*q+i.val, calc
    j.val*q+i.val < j.val*q+q := Nat.add_lt_add_left i.isLt _
    _ = (j.val+1)*q := (Nat.succ_mul ..).symm
    _ ≤ p*q := Nat.mul_le_mul_right _ j.isLt⟩ : Fin (p*q)))
    (fun i k h => show j.val*q+i.val < j.val*q+k.val from Nat.add_lt_add_left h _)

private theorem block_lt {p q : ℕ} {i j : Fin p} (h : i < j) (a b : Fin q) :
    block i a < block j b := by
  change i.val*q+a.val < j.val*q+b.val
  calc
    i.val*q+a.val < (i.val+1)*q := by rw [Nat.succ_mul]; omega
    _ ≤ j.val*q := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

private abbrev Record (n : ℕ) := Fin n → Fin n → Bool

private theorem realize_record [DecidableEq α] {n c : ℕ} (ht : 0 < t)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (cap : Fintype.card (Record n) * ((t*(t+1))*(2*n+1)) ≤ c)
    (routes : ∀ j, MarkedRoute (traceGraph A (C.paths j)) t) : HasRectangle A t := by
  classical
  let tag (z : Fin c) : Record n := fun i j => decide ((traceGraph A (C.paths z)).Adj i j)
  obtain ⟨f,b,hf⟩ := fiber tag cap
  let e (j : Fin t) (r : Fin (t+1)) : Fin (2*n+1) ↪o Fin c := (block (block j r)).trans f
  let z₀ := e ⟨0,ht⟩ 0 0
  obtain ⟨s,route⟩ := routes z₀
  apply build_grid ht A C ho meet s (traceGraph A (C.paths z₀)) route e
  · intro j k r l h a b
    apply f.strictMono
    apply block_lt
    rcases h with h | ⟨rfl,h⟩
    · exact block_lt h r l
    · exact (block j).strictMono h
  · intro j r a x y hxy
    have eq : tag (e j r a) = tag z₀ := (hf _).trans (hf _).symm
    exact of_decide_eq_true ((congrFun (congrFun eq x) y).trans (decide_eq_true hxy))

end Rectangle

/-! ## Cutting the staircase from the rectangle

At stage `i`, the tracks descend on one block of columns and then transfer
to the next block on distinct rows, with the rightmost track going first.
A horizontal test path meets the descending tracks in increasing order.
A vertical test path meets the transfers in decreasing order.
-/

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

end GroupOptimization.FenceTraversals

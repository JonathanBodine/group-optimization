module

public import GroupOptimization.Digraph.WallSubdivision
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.OuterThirdsFence
import GroupOptimization.Digraph.ResidualOrdering
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-! # From common contacts to a cylindrical wall

Choose one residual time for each intersection of a horizontal and a vertical.
A sparse directed conflict graph discards columns that hit each other's cuts.
On a Ramsey-homogeneous sample the row intervals yield the two possible
orientations of an ordered traversal family. -/

namespace GroupOptimization.LinkageWall

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure
open GroupOptimization.FenceTraversals (OrderedTraversals IsContactHullFamily at_arc arc_adj arcs_le pos pos_get lookup
  infix_offset unique_row ordered_pos start_pos finish_pos start_mem finish_mem Hits extremePositions
  slice_exact restrictL sortFn)
open GroupOptimization.OrderedReturns (IsOrdering IsClip RamseySize)
open scoped Classical

universe u
variable {V : Type u} {D : Digraph V} {p r k w n z : ℕ}

/-- An induced subgraph with outdegrees bounded by d has a vertex with at most
d predecessors. Remove both its neighborhoods before choosing the next vertex. -/
private theorem independent {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad] (d n : ℕ)
    (A : Finset α) (room : n*(2*d+1) ≤ A.card)
    (degree : ∀ x ∈ A, (A.filter (bad x)).card ≤ d) :
    ∃ B ⊆ A, B.card = n ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬bad x y := by
  classical
  induction n generalizing A with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at room
    have non := Finset.card_pos.mp (show 0 < A.card by omega)
    have small : ∃ x ∈ A, (A.filter (fun y ↦ bad y x)).card ≤ d := by
      by_contra! high
      exact (lt_irrefl (A.card • d)) (Finset.card_nsmul_lt_card_nsmul_of_lt_of_le'
        (s := A) (t := A) bad non high degree)
    obtain ⟨x,hx,small⟩ := small
    let killed := insert x ((A.filter (bad x)) ∪ (A.filter fun y ↦ bad y x))
    have loss : killed.card ≤ 2*d+1 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((Finset.card_union_le ..).trans
        (by have := degree x hx; omega)) 1)
    let rest := A \ killed
    have enough : n*(2*d+1) ≤ rest.card := by
      have h := Finset.card_le_card_sdiff_add_card (s := A) (t := killed)
      change A.card ≤ rest.card + killed.card at h
      omega
    have sub : rest ⊆ A := Finset.sdiff_subset
    obtain ⟨B,hB,sz,ok⟩ := ih rest enough (fun y hy ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (degree y (sub hy)))
    have good (y) (hy : y ∈ B) : y ≠ x ∧ ¬bad x y ∧ ¬bad y x := by
      have h := Finset.mem_sdiff.mp (hB hy)
      simpa [killed,h.1,not_or] using h.2
    refine ⟨insert x B,Finset.insert_subset hx (hB.trans sub),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h ↦ (good x h).1 rfl),sz]
    · intro a ha b hb ne
      by_cases ax : a = x
      · subst a
        exact (good b ((Finset.mem_insert.mp hb).resolve_left ne.symm)).2.1
      · have ha' := (Finset.mem_insert.mp ha).resolve_left ax
        rcases Finset.mem_insert.mp hb with eq | hb'
        · subst b; exact (good a ha').2.2
        · exact ok a ha' b hb' ne

private theorem take_labels {m l : ℕ} (A : Finset (Fin m)) (h : l ≤ A.card) :
    ∃ e : Fin l ↪o Fin m, ∀ j, e j ∈ A := by
  obtain ⟨B,hB,eq⟩ := Finset.exists_subset_card_eq h
  exact ⟨B.orderEmbOfFin eq,fun j ↦ hB (B.orderEmbOfFin_mem eq j)⟩

private abbrev Homogeneous {p H : ℕ} (f : Fin p → Fin H → ℤ) :=
  ∀ j l j' l', j<l → j'<l' → ∀ i i',
    compare (f i j) (f i' l) = compare (f i j') (f i' l')

private theorem swap_cmp {a b c d : ℤ} (h : compare a b = compare c d) :
    compare b a = compare d c := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (compare_gt_iff_gt.mpr lt).trans (compare_gt_iff_gt.mpr
      (compare_lt_iff_lt.mp (h.symm.trans (compare_lt_iff_lt.mpr lt)))).symm
  · exact (compare_eq_iff_eq.mpr eq.symm).trans (compare_eq_iff_eq.mpr
      (compare_eq_iff_eq.mp (h.symm.trans (compare_eq_iff_eq.mpr eq))).symm).symm
  · exact (compare_lt_iff_lt.mpr gt).trans (compare_lt_iff_lt.mpr
      (compare_gt_iff_gt.mp (h.symm.trans (compare_gt_iff_gt.mpr gt)))).symm

private theorem orient {p H m : ℕ} (f : Fin p → Fin H → ℤ) (hh : 2 ≤ H) (hp : 2*m ≤ p)
    (inj : ∀ i, Function.Injective (f i)) (hom : Homogeneous f) :
    ∃ (e : Equiv.Perm (Fin H)) (keep : Fin m ↪ Fin p),
      Homogeneous (fun i j ↦ f i (e j)) ∧ ∀ i, StrictMono (fun j ↦ f (keep i) (e j)) := by
  classical
  let j₀ : Fin H := ⟨0,by omega⟩
  let j₁ : Fin H := ⟨1,by omega⟩
  have step : j₀<j₁ := Nat.zero_lt_one
  have dir (i) : StrictMono (f i) ∨ StrictAnti (f i) := by
    rcases lt_or_gt_of_ne ((inj i).ne step.ne) with lt|gt
    · exact Or.inl fun _ _ h ↦ compare_lt_iff_lt.mp
        ((hom _ _ _ _ h step i i).trans (compare_lt_iff_lt.mpr lt))
    · exact Or.inr fun _ _ h ↦ compare_gt_iff_gt.mp
        ((hom _ _ _ _ h step i i).trans (compare_gt_iff_gt.mpr gt))
  let good := Finset.univ.filter (fun i ↦ StrictMono (f i))
  by_cases many : m ≤ good.card
  · obtain ⟨keep,hk⟩ := take_labels good many
    exact ⟨Equiv.refl _,keep.toEmbedding,hom,fun i ↦ (Finset.mem_filter.mp (hk i)).2⟩
  · obtain ⟨keep,hk⟩ := take_labels goodᶜ (l := m) (by rw [Finset.card_compl,Fintype.card_fin]; omega)
    refine ⟨Fin.revPerm,keep.toEmbedding,fun j l j' l' h h' i i' ↦
      swap_cmp (hom l.rev j.rev l'.rev j'.rev (Fin.rev_lt_rev.mpr h) (Fin.rev_lt_rev.mpr h') i' i),?_⟩
    intro i j l h
    have notMono : ¬ StrictMono (f (keep i)) := fun m ↦
      Finset.mem_compl.mp (hk i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
    exact ((dir (keep i)).resolve_left notMono) (Fin.rev_lt_rev.mpr h)

private def Inside (P : DirPath D) {H : Digraph V} (inc : ∀ {x y}, P.toDirWalk.HasArc x y → H.Adj x y) :
    DirPath H := ⟨⟨P.verts, P.nonempty, List.isChain_iff_getElem.mpr
      (fun i hi ↦ inc (at_arc _ i hi))⟩, P.nodup⟩

private def Stable [DecidableEq V] (P : DirPath D) (p : V → Prop) : Prop :=
  ∀ ⦃x y⦄, x ∈ P.verts → y ∈ P.verts → pos P x ≤ pos P y → p x → p y

private theorem stable_of_avoids [Fintype V] [DecidableEq V] {H : Digraph V} {U : Linkage D r}
    {b : V ⊕ V → ℤ} (ho : IsOrdering U H b) (P : DirPath D)
    (inc : ∀ {x y}, P.toDirWalk.HasArc x y → H.Adj x y) {z : ℤ}
    (ha : P.toDirWalk.Avoids (residualCut b z)) : Stable P (fun x ↦ residualTime b x ≤ z) := by
  intro x y hx hy hxy
  let Q := Inside P inc
  have s := (ho.2.2 z).2.2.2 Q ha
    (⟨pos P x, List.idxOf_lt_length_of_mem hx⟩ : Fin P.verts.length)
    (⟨pos P y, List.idxOf_lt_length_of_mem hy⟩ : Fin P.verts.length) hxy
  change residualTime b (P.verts.get _) ≤ z → residualTime b (P.verts.get _) ≤ z at s
  rwa [lookup hx, lookup hy] at s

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

private theorem clip_exists [DecidableEq V] {P : DirPath D} {Z : Set V}
    (hit : Hits P Z) (conv : ConvexOn P Z) : ∃ I, IsClip I P Z := by
  obtain ⟨a,b,ha,hb,bound⟩ := extremePositions P Z hit
  obtain ⟨I,sub,_,_,mem⟩ := slice_exact P a b (bound b hb).1
  refine ⟨I,sub,fun x ↦ (mem x).trans ⟨?_,?_⟩⟩
  · rintro ⟨hx,h₁,h₂⟩
    exact ⟨hx,conv (List.get_mem ..) hx (List.get_mem ..) (by rwa [pos_get]) (by rwa [pos_get]) ha hb⟩
  · rintro ⟨hx,hz⟩
    exact ⟨hx,bound ⟨_,List.idxOf_lt_length_of_mem hx⟩ ((lookup hx).symm ▸ hz)⟩

private theorem arc_pos [DecidableEq V] {P : DirPath D} {x y} (h : P.toDirWalk.HasArc x y) :
    x ∈ P.verts ∧ y ∈ P.verts ∧ pos P y = pos P x + 1 := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip,List.length_tail,lt_min_iff] at hi
  have hnext : i+1 < P.verts.length := by omega
  simp only [List.getElem_zip,List.getElem_tail,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨List.getElem_mem hi.1, List.getElem_mem hnext,
    (pos_get P ⟨i+1,hnext⟩).trans (congrArg (·+1) (pos_get P ⟨i,hi.1⟩)).symm⟩

private theorem time_mono [Fintype V] [DecidableEq V] {b : V ⊕ V → ℤ} {H : Digraph V}
    {U : Linkage D r} (ho : IsOrdering U H b) (i : Fin r) {x y}
    (hx : x ∈ (U.paths i).verts) (hy : y ∈ (U.paths i).verts)
    (xy : pos (U.paths i) x ≤ pos (U.paths i) y) : residualTime b x ≤ residualTime b y := by
  let P := U.paths i
  have mono (s t : ℕ) (hs : s < P.verts.length) (ht : t < P.verts.length) (st : s ≤ t) :
      residualTime b P.verts[s] ≤ residualTime b P.verts[t] := by
    induction t with
    | zero => obtain rfl := Nat.le_zero.mp st; rfl
    | succ t ih =>
      rcases lt_or_eq_of_le st with h|rfl
      · have edge := ho.2.1 _ _ (show U.arcGraph.Adj _ _ from ⟨i,at_arc P.toDirWalk t ht⟩)
        exact (ih (by omega) (by omega)).trans (edge.2.1.trans edge.2.2.1)
      · rfl
  have h := mono (pos P x) (pos P y) (List.idxOf_lt_length_of_mem hx) (List.idxOf_lt_length_of_mem hy) xy
  change residualTime b (P.verts.get _) ≤ residualTime b (P.verts.get _) at h
  rwa [lookup (P := P) hx, lookup (P := P) hy] at h

private def ofPieces {l m : ℕ} (P : Linkage D m) (e : Fin l ↪ Fin m) (Q : Fin l → DirPath D)
    (sub : ∀ i, (Q i).IsSubpath (P.paths (e i))) : Linkage D l where
  paths := Q
  disjoint := fun i j h _ hx hy ↦ P.disjoint (e.injective.ne h) ((sub i).sublist.subset hx)
    ((sub j).sublist.subset hy)

private theorem cut_convex [DecidableEq V] {d : V → ℤ} {lo hi : ℤ} {P : DirPath D}
    (lower : Stable P (fun x ↦ d x ≤ lo-1)) (upper : Stable P (fun x ↦ d x ≤ hi)) :
    ConvexOn P (d ⁻¹' Set.Icc lo hi) := by
  intro x y z hx hy hz xy yz xZ zZ
  refine ⟨?_,upper hx hy xy xZ.2⟩
  by_contra! bad
  exact (show ¬ d z ≤ lo-1 by have := zZ.1; omega) (lower hy hz yz (by omega))

private abbrev MonotoneOnPath [DecidableEq V] (P : DirPath D) (d : V → ℤ) :=
  ∀ ⦃x y⦄, x ∈ P.verts → y ∈ P.verts → pos P x ≤ pos P y → d x ≤ d y

private theorem mono_convex [DecidableEq V] {P : DirPath D} {d : V → ℤ} (mono : MonotoneOnPath P d)
    (lo hi : ℤ) : ConvexOn P (d ⁻¹' Set.Icc lo hi) :=
  fun _ _ _ hx hy hz h₁ h₂ f g ↦ ⟨f.1.trans (mono hx hy h₁),(mono hy hz h₂).trans g.2⟩

private theorem precedes [DecidableEq V] {P Q T : DirPath D}
    (h : ∀ ⦃x y⦄, x ∈ P.verts → x ∈ Q.verts → y ∈ P.verts → y ∈ T.verts → pos P x < pos P y) :
    PrecedesOn P Q T := by
  intro i j hi hj
  change i.val < j.val
  simpa only [pos_get] using h (List.get_mem ..) hi (List.get_mem ..) hj

private theorem same_column [Fintype V] [DecidableEq V] {c : ℕ} {Q : Linkage D c}
    {U : Linkage D r} {b : V ⊕ V → ℤ} (o : IsOrdering U Q.arcGraph b)
    {i : Fin r} {j k : Fin c} {x y : V} (hx : x ∈ (U.paths i).verts) (cx : x ∈ (Q.paths j).verts)
    (hy : y ∈ (U.paths i).verts) (cy : y ∈ (Q.paths k).verts) (eq : residualTime b x = residualTime b y) :
    j=k := by
  let P := U.paths i
  have keep {s t : ℕ} (hs : s<P.verts.length) (ht : t<P.verts.length) (st : s≤t) (j : Fin c)
      (h : P.verts[s] ∈ (Q.paths j).verts) (e : residualTime b P.verts[s]=residualTime b P.verts[t]) :
      P.verts[t] ∈ (Q.paths j).verts := by
    induction t with
    | zero => obtain rfl := Nat.le_zero.mp st; exact h
    | succ t ih =>
      rcases lt_or_eq_of_le st with lt|rfl
      · have ht' : t<P.verts.length := by omega
        have leg := o.2.1 _ _ (show U.arcGraph.Adj _ _ from ⟨i,at_arc _ t ht⟩)
        have below : residualTime b P.verts[s] ≤ residualTime b P.verts[t] := time_mono o i
          (List.getElem_mem hs) (List.getElem_mem ht') (by
            change pos P (P.verts.get ⟨s,hs⟩) ≤ pos P (P.verts.get ⟨t,ht'⟩)
            rw [pos_get,pos_get]; exact Nat.le_of_lt_succ lt)
        have eq' := le_antisymm below ((leg.2.1.trans leg.2.2.1).trans_eq e.symm)
        have prior := ih ht' (by omega) eq'
        have used : Q.arcGraph.Adj P.verts[t] P.verts[t+1] := by
          by_contra off
          exact (leg.2.2.2 off |>.trans_le leg.2.2.1).ne (eq'.symm.trans e)
        obtain ⟨l,arc⟩ := used
        obtain rfl := unique_row Q (arc_pos arc).1 prior
        exact (arc_pos arc).2.1
      · exact h
  obtain ⟨s,hs,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hy
  rcases le_total s t with st|ts
  · exact unique_row Q (keep hs ht st j cx eq) cy
  · exact unique_row Q cx (keep ht hs ts k cy eq.symm)

private theorem bad_paths [DecidableEq V] {m : ℕ} (U : Linkage D m) (X : Finset V) :
    (Finset.univ.filter fun i ↦ ¬ (U.paths i).toDirWalk.Avoids X).card ≤ X.card := by
  classical
  let fiber (v : V) := Finset.univ.filter fun i ↦ v ∈ (U.paths i).verts
  have one (v : V) : (fiber v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra ne
    exact U.disjoint ne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  apply (Finset.card_le_card (t := X.biUnion fiber) ?_).trans
    (by simpa using Finset.card_biUnion_le_card_mul X fiber 1 (fun v _ ↦ one v))
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  simp only [DirWalk.Avoids, not_forall, exists_prop, not_not] at h
  obtain ⟨v, hv,hX⟩ := h
  exact Finset.mem_biUnion.mpr ⟨v,hX, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩

private structure Sample [DecidableEq V] (P : Linkage D p) (Q : Linkage D r) (b : V ⊕ V → ℤ)
    (rows cols : ℕ) where
  row : Fin rows ↪ Fin p
  col : Fin cols ↪ Fin r
  mark : Fin rows → Fin cols → V
  onRow : ∀ i j, mark i j ∈ (P.paths (row i)).verts
  onCol : ∀ i j, mark i j ∈ (Q.paths (col j)).verts
  sorted : ∀ i, StrictMono (fun j ↦ residualTime b (mark i j))
  homogeneous : Homogeneous (fun i j ↦ residualTime b (mark i j))
  cuts : ∀ i j l, j ≠ l → Stable (Q.paths (col j)) (fun x ↦ residualTime b x ≤ residualTime b (mark i l))

private theorem interval_choice {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (lo hi : Fin (k*w) → ℤ) (non : ∀ i, lo i ≤ hi i) :
    (∃ e : Fin w ↪ Fin (k*w), ∀ i j, i < j → hi (e i) < lo (e j)) ∨
    ∃ (e : Fin k ↪ Fin (k*w)) (t : ℤ), ∀ i, t ∈ Set.Icc (lo (e i)) (hi (e i)) := by
  classical
  have bound : (w-1)*(k-1) < k*w := by
    rw [Nat.mul_comm k]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le k 1)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (show w-1<w by omega) hk)
  rcases DirectedPaths.main.{0}.2.2.2 _ _ _ lo hi non bound with ⟨I,hI,dis⟩ | ⟨t,ht⟩
  · obtain ⟨f,hf⟩ := take_labels I (show w ≤ I.card by omega)
    have earlier {i j : Fin w} (ne : i ≠ j) (le : lo (f i) ≤ lo (f j)) :
        hi (f i) < lo (f j) := by
      by_contra! bad
      exact Set.disjoint_left.mp (dis _ (hf i) _ (hf j) (f.injective.ne ne))
        (show lo (f j) ∈ Set.Icc _ _ from ⟨le,bad⟩) ⟨le_rfl,non _⟩
    have inj : Function.Injective (fun i ↦ lo (f i)) := by
      intro i j eq
      by_contra ne
      exact (earlier ne eq.le).not_ge (eq.symm.le.trans (non _))
    obtain ⟨e,he⟩ := sortFn _ inj
    exact Or.inl ⟨e.toEmbedding.trans f.toEmbedding,fun i j h ↦ earlier (e.injective.ne h.ne) (he h).le⟩
  · obtain ⟨f,hf⟩ := take_labels _ (l := k) (by omega : k ≤ (Finset.univ.filter
      (fun i ↦ lo i ≤ t ∧ t ≤ hi i)).card)
    exact Or.inr ⟨f.toEmbedding,t,fun i ↦ (Finset.mem_filter.mp (hf i)).2⟩

/-- In the first orientation the longitudinals are entire anchored verticals.
In the other orientation all traversals have distinct vertical carriers. -/
private structure Traversals (Q : Linkage D r) (k w : ℕ) where
  L : Linkage D k
  C : Linkage D w
  ordered : OrderedTraversals L C
  carriers : (∃ e : Fin k ↪ Fin r, ∀ i, L.paths i = Q.paths (e i)) ∨
    (∃ e : Fin w ↪ Fin r, ∀ i, (C.paths i).IsSubpath (Q.paths (e i)))

private abbrev colsNeeded (k w : ℕ) := 3*w + k + 3

section Bands

variable [Fintype V] [DecidableEq V] {P : Linkage D p} {Q : Linkage D r} {b : V ⊕ V → ℤ}
variable (S : Sample P Q b (k*w) (colsNeeded k w))

private abbrev firstCol (k w : ℕ) : Fin (colsNeeded k w) := ⟨0,by dsimp [colsNeeded]; omega⟩
private abbrev lastCol (k w : ℕ) : Fin (colsNeeded k w) :=
  ⟨colsNeeded k w - 1,by dsimp [colsNeeded]; omega⟩
private abbrev time (i j) := residualTime b (S.mark i j)
private abbrev low (i) := time S i (firstCol k w)
private abbrev high (i) := time S i (lastCol k w)

omit [Fintype V] in
private theorem time_bounds (i j) : time S i j ∈ Set.Icc (low S i) (high S i) :=
  ⟨(S.sorted i).monotone (show firstCol k w ≤ j from Nat.zero_le _),
   (S.sorted i).monotone (show j ≤ lastCol k w from Nat.le_pred_of_lt j.isLt)⟩

private theorem from_disjoint (ord : IsOrdering P Q.arcGraph b)
    (pick : Fin w ↪ Fin (k*w)) (sep : ∀ i j, i<j → high S (pick i) < low S (pick j)) :
    Nonempty (Traversals Q k w) := by
  let col : Fin k ↪ Fin (colsNeeded k w) := Fin.castLEEmb (by dsimp [colsNeeded]; omega)
  let rows := (Fin.revPerm.toEmbedding.trans pick).trans S.row
  let band i := (residualTime b) ⁻¹' Set.Icc (low S (pick i)) (high S (pick i))
  have clips (i : Fin w) : ∃ path, IsClip path (P.paths (S.row (pick i))) (band i) := by
    let j := firstCol k w
    exact clip_exists ⟨_,S.onRow (pick i) j,time_bounds S _ j⟩
      (mono_convex (fun _ _ hx hy le ↦ time_mono ord _ hx hy le) _ _)
  choose path clip using clips
  let L := restrictL Q (col.trans S.col)
  let C := ofPieces P rows (fun i ↦ path i.rev) (fun i ↦ (clip i.rev).1)
  refine ⟨⟨L,C,⟨?_,?_⟩,Or.inl ⟨col.trans S.col,fun _ ↦ rfl⟩⟩⟩
  · intro j i
    exact ⟨_,S.onCol (pick i.rev) (col j),((clip i.rev).2 _).mpr
      ⟨S.onRow _ _,time_bounds S _ _⟩⟩
  · intro j i i' lt
    apply precedes
    intro x y hx xi hy yi
    by_contra! rev
    have diff : col j ≠ lastCol k w := by
      intro eq
      have num := congrArg Fin.val eq
      change j.val = 3*w+k+3-1 at num
      omega
    have byY := ((clip i'.rev).2 _ |>.mp yi).2.2
    have atX := ((clip i.rev).2 _ |>.mp xi).2.1
    have upper := S.cuts (pick i'.rev) (col j) (lastCol k w) diff hy hx rev byY
    exact (sep _ _ (Fin.rev_lt_rev.mpr lt)).not_ge (atX.trans upper)

omit [Fintype V] in
private theorem column_order (pick : Fin k ↪ Fin (k*w)) (t : ℤ)
    (inside : ∀ i, t ∈ Set.Icc (low S (pick i)) (high S (pick i)))
    {j l : Fin (colsNeeded k w)} (jl : j < l) (i a : Fin k) :
    time S (pick i) j < time S (pick a) l := by
  let fst := firstCol k w
  let snd : Fin (colsNeeded k w) := ⟨1,by dsimp [colsNeeded]; omega⟩
  let last := lastCol k w
  have fs : fst<snd := Nat.zero_lt_one
  have sl : snd<last := by change 1 < 3*w+k+3-1; omega
  have comp (s t : Fin (colsNeeded k w)) (h : s<t) :=
    S.homogeneous _ _ _ _ jl h (pick i) (pick a)
  rcases lt_trichotomy (time S (pick i) j) (time S (pick a) l) with ok|eq|gt
  · exact ok
  · have eq' (d) (h : fst<d) := compare_eq_iff_eq.mp
        ((comp fst d h).symm.trans (compare_eq_iff_eq.mpr eq))
    exact ((S.sorted (pick a) sl).ne ((eq' snd fs).symm.trans (eq' last (fs.trans sl)))).elim
  · have far := compare_gt_iff_gt.mp ((comp fst last (fs.trans sl)).symm.trans (compare_gt_iff_gt.mpr gt))
    exact (far.not_ge ((inside i).1.trans (inside a).2)).elim

private def tripleCol (k : ℕ) {w : ℕ} (o : Fin 3) : Fin w ↪ Fin (colsNeeded k w) :=
  ⟨fun i ↦ ⟨3*i.val+o.val,by have := i.isLt; have := o.isLt; dsimp [colsNeeded]; omega⟩,
   fun i j eq ↦ Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)⟩

private theorem from_common (ord : IsOrdering P Q.arcGraph b) (hk : 0<k)
    (pick : Fin k ↪ Fin (k*w)) (t : ℤ)
    (inside : ∀ i, t ∈ Set.Icc (low S (pick i)) (high S (pick i))) :
    Nonempty (Traversals Q k w) := by
  let ref : Fin k := ⟨0,hk⟩
  let left := tripleCol k (w := w) 0
  let mid := tripleCol k (w := w) 1
  let right := tripleCol k (w := w) 2
  let lo (i : Fin w) := time S (pick ref) (left i) + 1
  let hi (i : Fin w) := time S (pick ref) (right i)
  let band i := (residualTime b) ⁻¹' Set.Icc (lo i) (hi i)
  have lm (i) : left i < mid i := by change 3*_+0 < 3*_+1; omega
  have mr (i) : mid i < right i := by change 3*_+1 < 3*_+2; omega
  have between (i j) : time S (pick j) (mid i) ∈ Set.Icc (lo i) (hi i) :=
    ⟨column_order S pick t inside (lm i) ref j, (column_order S pick t inside (mr i) j ref).le⟩
  have clips (i : Fin w) : ∃ path, IsClip path (Q.paths (S.col (mid i))) (band i) := by
    apply clip_exists ⟨_,S.onCol (pick ref) (mid i),between i ref⟩
    apply cut_convex
    · simpa only [lo,Int.add_sub_cancel] using S.cuts (pick ref) (mid i) (left i) (lm i).ne'
    · exact S.cuts (pick ref) (mid i) (right i) (mr i).ne
  choose path clip using clips
  let rows := pick.trans S.row
  let L := restrictL P rows
  let C := ofPieces Q (mid.trans S.col) path (fun i ↦ (clip i).1)
  refine ⟨⟨L,C,⟨?_,?_⟩,Or.inr ⟨mid.trans S.col,fun i ↦ (clip i).1⟩⟩⟩
  · intro j i
    exact ⟨_,S.onRow (pick j) (mid i),((clip i).2 _).mpr ⟨S.onCol _ _,between i j⟩⟩
  · intro j i i' lt
    apply precedes
    intro x y hx xi hy yi
    by_contra! rev
    have lower := ((clip i').2 _ |>.mp yi).2.1
    have upper := ((clip i).2 _ |>.mp xi).2.2
    have mono := time_mono ord (rows j) hy hx rev
    have gap : right i < left i' := by
      change 3*i.val+2 < 3*i'.val+0
      omega
    have sep := column_order S pick t inside gap ref ref
    change time S (pick ref) (left i') + 1 ≤ _ at lower
    change residualTime b x ≤ time S (pick ref) (right i) at upper
    omega

end Bands

section Returns
variable [DecidableEq V]

private abbrev values {n : ℕ} (f : Fin n → V) := Finset.univ.image f

private theorem values_card (f : Fin n → V) (inj : Function.Injective f) : (values f).card = n := by
  simp [values, Finset.card_image_of_injective _ inj]

private theorem choose_indices {m : ℕ} {f : Fin n → V} {g : Fin m → V}
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ values g) :
    ∃ e : Fin n ↪ Fin m, ∀ i, f i = g (e i) := by
  have pre (i) : ∃ j, f i = g j := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (mem i)
    exact ⟨j,eq.symm⟩
  choose e he using pre
  exact ⟨⟨e,fun i j eq ↦ inj ((he i).trans ((congrArg g eq).trans (he j).symm))⟩,he⟩

omit [DecidableEq V] in
private theorem on_family_inj {L : Linkage D r} {e : Fin n ↪ Fin r} {f : Fin n → V}
    (onPath : ∀ i, f i ∈ (L.paths (e i)).verts) : Function.Injective f :=
  fun i j eq ↦ e.injective (unique_row L (onPath i) (eq ▸ onPath j))

omit [DecidableEq V] in
private theorem starts_inj (L : Linkage D r) : Function.Injective (fun i ↦ (L.paths i).start) :=
  on_family_inj (e := Function.Embedding.refl _) (fun i ↦ start_mem (L.paths i))

omit [DecidableEq V] in
private theorem ends_inj (L : Linkage D r) : Function.Injective (fun i ↦ (L.paths i).finish) :=
  on_family_inj (e := Function.Embedding.refl _) (fun i ↦ finish_mem (L.paths i))

private noncomputable def reached (D : Digraph V) (X A B : Finset V) :=
  B.filter fun y ↦ ∃ x ∈ A, WalkAvoiding D x y X

/-- Cutting X vertices from each of c disjoint path families can lose at most
c*|X| terminals. Compose the inequalities at the actual intermediate terminals. -/
private def Transfer (D : Digraph V) (A B : Finset V) (c : ℕ) : Prop :=
  ∀ X S : Finset V, S ⊆ A → S.card ≤ (reached D X S B).card + c*X.card

omit [DecidableEq V] in
private theorem Transfer.trans {A B C : Finset V} {a b : ℕ}
    (ab : Transfer D A B a) (bc : Transfer D B C b) : Transfer D A C (a+b) := by
  intro X S sub
  let M := reached D X S B
  have first := ab X S sub
  have second := bc X M (Finset.filter_subset ..)
  have subset : reached D X M C ⊆ reached D X S C := by
    intro z hz
    obtain ⟨hc,y,hy,p⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,x,hx,q⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hc,x,hx,OuterReturns.walk_trans q p⟩
  change S.card ≤ M.card + a*X.card at first
  rw [Nat.add_mul]
  have := Finset.card_le_card subset
  omega

omit [DecidableEq V] in
private theorem Transfer.weaken {A B : Finset V} {a b : ℕ}
    (f : Transfer D A B a) (le : a ≤ b) : Transfer D A B b :=
  fun X S h ↦ (f X S h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

private theorem path_transfer (L : Linkage D r) (e : Fin n ↪ Fin r) (s t : Fin n → V)
    (hs : ∀ i, s i ∈ (L.paths (e i)).verts) (ht : ∀ i, t i ∈ (L.paths (e i)).verts)
    (forward : ∀ i, pos (L.paths (e i)) (s i) ≤ pos (L.paths (e i)) (t i)) :
    Transfer D (values s) (values t) 1 := by
  classical
  intro X S sub
  let I := Finset.univ.filter (fun i ↦ s i ∈ S)
  let dirty := Finset.univ.filter (fun i ↦ ¬(L.paths (e i)).toDirWalk.Avoids X)
  let good := I \ dirty
  have cover : S ⊆ I.image s := by
    intro v hv
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub hv)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ hv⟩,eq⟩
  have sc : S.card ≤ I.card := (Finset.card_le_card cover).trans Finset.card_image_le
  have dc : dirty.card ≤ X.card := bad_paths (restrictL L e) X
  have losses : I.card ≤ good.card + dirty.card := Finset.card_le_card_sdiff_add_card
  have target : good.image t ⊆ reached D X S (values t) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have hit := Finset.mem_sdiff.mp hi
    have clean : (L.paths (e i)).toDirWalk.Avoids X := by
      by_contra miss
      exact hit.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),s i,
      (Finset.mem_filter.mp hit.1).2,OuterReturns.walk_segment _ (hs i) (ht i) (forward i) clean⟩
  have tc := Finset.card_le_card target
  rw [Finset.card_image_of_injective _ (on_family_inj ht)] at tc
  omega

private theorem start_first (P : DirPath D) (x : V) : pos P P.start ≤ pos P x := by
  rw [start_pos]; exact Nat.zero_le _

private theorem end_last (P : DirPath D) {x : V} (hx : x ∈ P.verts) : pos P x ≤ pos P P.finish := by
  rw [finish_pos]
  exact Nat.le_pred_of_lt (List.idxOf_lt_length_of_mem hx)

private theorem whole_transfer (L : Linkage D r) (e : Fin n ↪ Fin r) :
    Transfer D (values fun i ↦ (L.paths (e i)).start) (values fun i ↦ (L.paths (e i)).finish) 1 :=
  path_transfer L e _ _ (fun _ ↦ start_mem _) (fun _ ↦ finish_mem _) (fun _ ↦ start_first ..)

private def bottom (Q : Linkage D r) (e : Fin n ↪ Fin r) (a : Fin n → V) : Prop :=
  Transfer D (values a) (values fun i ↦ (Q.paths (e i)).finish) 2
private def top (Q : Linkage D r) (e : Fin n ↪ Fin r) (a : Fin n → V) : Prop :=
  Transfer D (values fun i ↦ (Q.paths (e i)).start) (values a) 2

private theorem anchor_transfer {Q : Linkage D r} {A : Finset V}
    (anc : AnchoredAt Q A) (linked : WellLinked D A)
    (e f : Fin n ↪ Fin r) :
    Transfer D (values fun i ↦ (Q.paths (e i)).finish) (values fun i ↦ (Q.paths (f i)).start) 3 := by
  obtain ⟨⟨head,ha,he⟩,tail,te,ta⟩ := anc
  obtain ⟨live,hl⟩ := choose_indices ((ends_inj Q).comp e.injective) (g := fun i ↦ (tail.paths i).start)
    (fun i ↦ show (Q.paths (e i)).finish ∈ tail.starts from te ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨back,hb⟩ := choose_indices ((starts_inj Q).comp f.injective) (g := fun i ↦ (head.paths i).finish)
    (fun i ↦ show (Q.paths (f i)).start ∈ head.ends from he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let S := values (fun i ↦ (tail.paths (live i)).finish)
  let T := values (fun i ↦ (head.paths (back i)).start)
  have sA : S ⊆ A := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ta (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have tA : T ⊆ A := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have card : S.card = T.card := (values_card _ ((ends_inj tail).comp live.injective)).trans
    (values_card _ ((starts_inj head).comp back.injective)).symm
  obtain ⟨M,hm,ht⟩ := linked S T sA tA card
  have middle : Transfer D S T 1 :=
    hm ▸ ht ▸ whole_transfer M (Function.Embedding.refl _)
  have first := whole_transfer tail live
  have last := whole_transfer head back
  change (∀ i, (Q.paths (e i)).finish = (tail.paths (live i)).start) at hl
  change (∀ i, (Q.paths (f i)).start = (head.paths (back i)).finish) at hb
  rw [funext hl,funext hb]
  exact (first.trans middle).trans last

private abbrev reserveCount (n w : ℕ) := n+w+n

private def early (n w : ℕ) : Fin n ↪ Fin (reserveCount n w) := Fin.castLEEmb (by dsimp [reserveCount]; omega)
private def center (n w : ℕ) : Fin w ↪o Fin (reserveCount n w) where
  toFun i := ⟨n+i.val,by have := i.isLt; dsimp [reserveCount]; omega⟩
  inj' := fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  map_rel_iff' := by intro i j; exact Nat.add_le_add_iff_left
private def late (n w : ℕ) : Fin n ↪ Fin (reserveCount n w) := Fin.natAddEmb (n+w)

omit [DecidableEq V] in
private theorem middle_ordered {Q : Linkage D r} (T : Traversals Q k (reserveCount n w)) :
    OrderedTraversals T.L (restrictL T.C (center n w).toEmbedding) :=
  ⟨fun j i ↦ T.ordered.1 j (center n w i),fun j i l h ↦ T.ordered.2 j (center n w i) (center n w l) ((center n w).strictMono h)⟩

/-- Connect the actual hull endpoints to distinct members of the anchoring
linkage on each side. An outer traversal is used only by its assigned port. -/
private theorem port_access {Q : Linkage D r} (T : Traversals Q k (reserveCount n w))
    (H : Linkage D k) (hull : IsContactHullFamily T.L (restrictL T.C (center n w).toEmbedding) H)
    (be te : Fin n ↪ Fin k) :
    ∃ f g : Fin n ↪ Fin r, bottom Q f (fun i ↦ (H.paths (be i)).finish) ∧
      top Q g (fun i ↦ (H.paths (te i)).start) := by
  let B i := (H.paths (be i)).finish
  let A i := (H.paths (te i)).start
  have onB (i) : B i ∈ (T.L.paths (be i)).verts :=
    (hull (be i)).1.sublist.subset (finish_mem _)
  have onA (i) : A i ∈ (T.L.paths (te i)).verts :=
    (hull (te i)).1.sublist.subset (start_mem _)
  rcases T.carriers with ⟨e,actual⟩ | ⟨e,sub⟩
  · have BQ (i) : B i ∈ (Q.paths (e (be i))).verts := actual _ ▸ onB i
    have AQ (i) : A i ∈ (Q.paths (e (te i))).verts := actual _ ▸ onA i
    exact ⟨be.trans e,te.trans e,
      (path_transfer Q (be.trans e) B _ BQ (fun _ ↦ finish_mem _) (fun i ↦ end_last _ (BQ i))).weaken (by decide),
      (path_transfer Q (te.trans e) _ A (fun _ ↦ start_mem _) AQ (fun _ ↦ start_first ..)).weaken (by decide)⟩
  · choose u ul uc using fun i ↦ T.ordered.1 (be i) (late n w i)
    choose v vl vc using fun i ↦ T.ordered.1 (te i) (early n w i)
    have ub (i) : pos (T.L.paths (be i)) (B i) ≤ pos (T.L.paths (be i)) (u i) := by
      have hit := (hull (be i)).2 _ |>.mp (finish_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (hull_iff.mp hit).2.2
      have before : center n w j < late n w i := by
        change n+j.val < n+w+i.val
        omega
      exact le.trans (ordered_pos (T.ordered.2 (be i) _ _ before) hx (ul i) hj (uc i)).le
    have va (i) : pos (T.L.paths (te i)) (v i) ≤ pos (T.L.paths (te i)) (A i) := by
      have hit := (hull (te i)).2 _ |>.mp (start_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (hull_iff.mp hit).2.1
      have before : early n w i < center n w j := by
        change i.val < n+j.val
        omega
      exact (ordered_pos (T.ordered.2 (te i) _ _ before) (vl i) hx (vc i) hj).le.trans le
    let f := (late n w).trans e
    let g := (early n w).trans e
    have uQ (i) : u i ∈ (Q.paths (f i)).verts := (sub _).sublist.subset (uc i)
    have vQ (i) : v i ∈ (Q.paths (g i)).verts := (sub _).sublist.subset (vc i)
    exact ⟨f,g,
      (path_transfer T.L be B u onB ul ub).trans
        (path_transfer Q f u _ uQ (fun _ ↦ finish_mem _) (fun i ↦ end_last _ (uQ i))),
      (path_transfer Q g _ v (fun _ ↦ start_mem _) vQ (fun _ ↦ start_first ..)).trans
        (path_transfer T.L te v A vl onA va)⟩

private def thirdBot (n : ℕ) : Fin n ↪ Fin (3*n) :=
  ⟨fun i ↦ ⟨2*n+i.val,by have := i.isLt; omega⟩,fun i j eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

private def thirdTop (n : ℕ) : Fin n ↪ Fin (3*n) := Fin.castLEEmb (by omega)

/-- Seven path families suffice through the two reserves, the anchors and the
well-linked middle. Menger then gives full, freely paired outer-third returns. -/
private theorem outer_returns [Fintype V] {Q : Linkage D r} {A : Finset V} {m a : ℕ}
    (n_eq : n=7*m) (anc : AnchoredAt Q A) (linked : WellLinked D A)
    (T : Traversals Q k (reserveCount n w)) (H : Linkage D k)
    (hull : IsContactHullFamily T.L (restrictL T.C (center n w).toEmbedding) H)
    (F : AlternatingFence D a (3*n)) (tops : F.cols.starts ⊆ H.starts) (bots : F.cols.ends ⊆ H.ends) :
    ∃ R : Linkage D m, OuterReturns.OuterThirdReturns F R := by
  let B (i : Fin n) := (F.cols.paths (thirdBot n i)).finish
  let A' (i : Fin n) := (F.cols.paths (thirdTop n i)).start
  have binj : Function.Injective B := (ends_inj F.cols).comp (thirdBot n).injective
  have tinj : Function.Injective A' := (starts_inj F.cols).comp (thirdTop n).injective
  obtain ⟨be,hb⟩ := choose_indices (f := B) (g := fun i ↦ (H.paths i).finish) binj
    (fun i ↦ bots (Finset.mem_image_of_mem _ (Finset.mem_univ (thirdBot n i))))
  obtain ⟨te,ht⟩ := choose_indices (f := A') (g := fun i ↦ (H.paths i).start) tinj
    (fun i ↦ tops (Finset.mem_image_of_mem _ (Finset.mem_univ (thirdTop n i))))
  obtain ⟨f,g,bottomPaths,topPaths⟩ := port_access T H hull be te
  have seven : Transfer D (values B) (values A') 7 := by
    rw [funext hb,funext ht]
    exact (Transfer.trans bottomPaths (anchor_transfer anc linked f g)).trans topPaths
  have existsR := (setMenger D (values B) (values A') m).mpr (by
    intro X small
    have bound := seven X (values B) (Finset.Subset.refl _)
    rw [values_card B binj] at bound
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (reached D X (values B) (values A')).card by omega)
    obtain ⟨hy,x,hx,path⟩ := Finset.mem_filter.mp hy
    exact ⟨x,hx,y,hy,path⟩)
  obtain ⟨R,rs,re⟩ := existsR
  refine ⟨R,fun i ↦ ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (rs (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (re (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨⟨thirdBot n j, by change 3*n - 3*n/3 ≤ 2*n + j.val; omega,hj.symm⟩,
    ⟨thirdTop n l,by change l.val < 3*n/3; omega,hl.symm⟩⟩

end Returns

end GroupOptimization.LinkageWall

module

public import GroupOptimization.Statements.GridRows
import GroupOptimization.Digraph.ResidualOrdering
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup

/-!
# Whole-row grids

First retain rows that agree on the order of the column blocks. Along a column, the
interval from the first to the last visit to each retained row gives either many disjoint
intervals or many intervals with a common point. In the latter case there are paths in
both directions between an earliest root and every other candidate mark in the trace graph.
Pair Ramsey applied to membership in these paths selects the ordered marks.

Thin the columns to those with the same marks and trace graph. Each bridge between
successive marks gets its own interval of original columns. Traversing a simple trace
path uses at most one intermediate row for each pair of successive trace arcs. Trim the
result to its last exit from the departing mark before its first arrival at the next.
Joining the bridges along the whole rows produces the grid. A final transfer on the last
row gives positive length at every size. The deletion argument uses a forward-closed
set in the remaining union with more row starts than row ends.
-/

public section

namespace GroupOptimization.GridRows

open GroupOptimization.DirectedPaths

universe u
variable {α : Type u} {D : Digraph α} {t : ℕ}

/-- Position in a simple path. At vertices of the path this is inverse to lookup. -/
private abbrev pos [DecidableEq α] (P : DirPath D) (v : α) := P.verts.idxOf v

private theorem pos_get [DecidableEq α] (P : DirPath D) (a : Fin P.verts.length) :
    pos P (P.verts.get a) = a := List.get_idxOf P.nodup a

private theorem lookup [DecidableEq α] {P : DirPath D} {x : α} (hx : x ∈ P.verts) :
    P.verts.get ⟨pos P x, List.idxOf_lt_length_of_mem hx⟩ = x := List.idxOf_get _

private theorem arc_pos [DecidableEq α] {P : DirPath D} {x y : α}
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

private theorem at_arc (P : DirPath D) (k : ℕ) (hk : k+1 < P.verts.length) :
    P.toDirWalk.HasArc P.verts[k] P.verts[k+1] := by
  have h : k < (P.verts.zip P.verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem h

private theorem infix_offset [DecidableEq α] {I P : DirPath D} (h : I.IsSubpath P) :
    ∃ d, (∀ x ∈ I.verts, pos P x = d + pos I x) ∧ d + I.verts.length ≤ P.verts.length := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨a.length, ?_, by rw [← he]; simp⟩
  intro x hx
  have hdis := (List.nodup_append.mp (he ▸ P.nodup)).1.disjoint
  have hpre : x ∉ a := fun ha => hdis ha hx
  unfold pos
  rw [← he, List.idxOf_append_of_mem (List.mem_append_right _ hx),
    List.idxOf_append_of_notMem hpre]

private theorem unique_row {n : ℕ} (H : Linkage D n) {i k : Fin n} {v : α}
    (hi : v ∈ (H.paths i).verts) (hk : v ∈ (H.paths k).verts) : i = k :=
  Classical.byContradiction fun h => H.disjoint h hi hk

private theorem ordered_pos [DecidableEq α] {P A B : DirPath D}
    (h : PrecedesOn P A B) {v w : α} (hv : v ∈ P.verts) (hw : w ∈ P.verts)
    (ha : v ∈ A.verts) (hb : w ∈ B.verts) : pos P v < pos P w :=
  h _ _ ((lookup hv).symm ▸ ha) ((lookup hw).symm ▸ hb)

private theorem pos_inj [DecidableEq α] {P : DirPath D} {x y : α}
    (hx : x ∈ P.verts) (_hy : y ∈ P.verts) (h : pos P x = pos P y) : x = y :=
  (List.idxOf_inj hx).1 h

private theorem start_pos [DecidableEq α] (P : DirPath D) : pos P P.start = 0 := by
  simpa [DirWalk.start, List.head_eq_getElem] using
    pos_get P ⟨0, List.length_pos_iff.mpr P.nonempty⟩

private theorem finish_pos [DecidableEq α] (P : DirPath D) :
    pos P P.finish = P.verts.length - 1 := by
  have hp := List.length_pos_iff.mpr P.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using
    pos_get P ⟨P.verts.length-1, by omega⟩

private theorem arc_of_pos [DecidableEq α] {P : DirPath D} {x y : α}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (h : pos P y = pos P x + 1) :
    P.toDirWalk.HasArc x y := by
  have hb := List.idxOf_lt_length_of_mem hy
  have hi : pos P x + 1 < P.verts.length := h ▸ hb
  have ha := at_arc P (pos P x) hi
  have ey : P.verts[pos P x + 1] = y := by
    trans P.verts[pos P y]
    · congr 1; omega
    · exact lookup hy
  simpa only [show P.verts[pos P x] = x from lookup hx, ey] using ha

private theorem carries_arc [DecidableEq α] {I P : DirPath D} (hI : I.IsSubpath P)
    {x y : α} (ha : I.toDirWalk.HasArc x y) : P.toDirWalk.HasArc x y := by
  obtain ⟨hx,hy,he⟩ := arc_pos ha
  obtain ⟨d,hd,_⟩ := infix_offset hI
  exact arc_of_pos (hI.sublist.subset hx) (hI.sublist.subset hy)
    (by rw [hd _ hy, hd _ hx, he]; omega)

private theorem crossing_arc [DecidableEq α] {I H : DirPath D} (hI : I.IsSubpath H)
    {u v x y : α} (he : H.toDirWalk.HasArc u v) (hx : x ∈ I.verts) (hy : y ∈ I.verts)
    (hlo : pos H x ≤ pos H u) (hhi : pos H u < pos H y) : I.toDirWalk.HasArc u v := by
  obtain ⟨d,hd,_⟩ := infix_offset hI
  obtain ⟨hu,hv,heq⟩ := arc_pos he
  rw [hd _ hx] at hlo
  rw [hd _ hy] at hhi
  let k := pos H u - d
  have hyb : pos I y < I.verts.length := List.idxOf_lt_length_of_mem hy
  have hk : k+1 < I.verts.length := by dsimp [k]; omega
  have val (a : Fin I.verts.length) :
      pos H (I.verts.get a) = d + a := (hd _ (List.get_mem ..)).trans (by rw [pos_get])
  have e₁ : I.verts[k] = u := pos_inj (hI.sublist.subset (List.getElem_mem (by omega))) hu
    (by have := val ⟨k, by omega⟩; dsimp [k] at *; omega)
  have e₂ : I.verts[k+1] = v := pos_inj (hI.sublist.subset (List.getElem_mem hk)) hv
    (by have := val ⟨k+1, hk⟩; dsimp [k] at *; omega)
  simpa only [e₁,e₂] using at_arc I k hk

private theorem endpoint_closed {G : Digraph α} (P : DirPath G) (F : α → Prop)
    (closed : ∀ x y, G.Adj x y → F x → F y) (hs : F P.start) : F P.finish := by
  have all (k : ℕ) (hk : k < P.verts.length) : F P.verts[k] := by
    induction k with
    | zero => simpa [DirWalk.start, List.head_eq_getElem] using hs
    | succ k ih => exact closed _ _ (List.isChain_iff_getElem.mp P.chain k hk) (ih (by omega))
  have hp := List.length_pos_iff.mpr P.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using all (P.verts.length-1) (by omega)

private theorem count_endpoints [DecidableEq α] {G : Digraph α} {n : ℕ}
    (L : Linkage G n) (F : α → Prop) [DecidablePred F]
    (closed : ∀ x y, G.Adj x y → F x → F y) :
    (L.starts.filter F).card ≤ (L.ends.filter F).card := by
  have card_eq (f : Fin n → α) (hf : Function.Injective f) :
      ((Finset.univ.image f).filter F).card = (Finset.univ.filter (fun i => F (f i))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
  have inj (f : Fin n → α) (h : ∀ i, f i ∈ (L.paths i).verts) : Function.Injective f :=
    fun i j he => unique_row L (h i) (he ▸ h j)
  rw [Linkage.starts, Linkage.ends,
    card_eq (fun i => (L.paths i).start) (inj _ (fun _ => List.head_mem _)),
    card_eq (fun i => (L.paths i).finish) (inj _ (fun _ => List.getLast_mem _))]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, endpoint_closed _ F closed (Finset.mem_filter.mp hi).2⟩

/-- A cut follows one row up to the deleted arc. Forward closure on the columns respects
all row contacts. After deletion the cut traps more starts than there are ends inside. -/
private theorem grid_minimal [DecidableEq α] {H V : Linkage D t}
    (I : Fin t → Fin t → DirPath D) (hI : ∀ i j, IsIntersection (I i j) (H.paths i) (V.paths j))
    (hord : ∀ j i k, i < k → PrecedesOn (V.paths j) (I i j) (I k j)) :
    RelMinimal H V.arcGraph := by
  classical
  rintro u v ⟨a, he⟩ hex ⟨L,hS,hT⟩
  let high (i : Fin t) (x : α) := a < i ∨ (i = a ∧ pos (H.paths a) x ≤ pos (H.paths a) u)
  let base (x : α) := ∃ i, x ∈ (H.paths i).verts ∧ high i x
  let F (y : α) := base y ∨ ∃ j x, base x ∧ x ∈ (V.paths j).verts ∧
    y ∈ (V.paths j).verts ∧ pos (V.paths j) x ≤ pos (V.paths j) y
  have onRow {i y} (hy : y ∈ (H.paths i).verts) : F y ↔ high i y := by
    refine ⟨?_, fun h => Or.inl ⟨i,hy,h⟩⟩
    rintro (⟨k,hk,h⟩ | ⟨j,x,⟨k,hx,h⟩,hxj,hyj,hle⟩)
    · exact unique_row H hk hy ▸ h
    have ix := (hI k j).2.2 x hx hxj
    have iy := (hI i j).2.2 y hy hyj
    have hki : k ≤ i := le_of_not_gt fun hgt =>
      hle.not_gt (ordered_pos (hord j i k hgt) hyj hxj iy ix)
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl (h.trans_le hki)
    rcases lt_or_eq_of_le hki with hi | rfl
    · exact Or.inl hi
    refine Or.inr ⟨rfl, le_of_not_gt ?_⟩
    intro bad
    exact hex ⟨j, carries_arc (hI k j).2.1 (crossing_arc (hI k j).1 he ix iy h bad)⟩
  have closed : ∀ x y, (deleteArc (V.arcGraph ⊔ H.arcGraph) u v).Adj x y → F x → F y := by
    rintro x y ⟨(⟨j,hj⟩ | ⟨k,hk⟩), hne⟩ h
    · obtain ⟨hx,hy,hs⟩ := arc_pos hj
      rcases h with hb | ⟨l,z,hb,hz,hxl,hle⟩
      · exact Or.inr ⟨j,x,hb,hx,hy,by omega⟩
      obtain rfl := unique_row V hxl hx
      exact Or.inr ⟨l,z,hb,hz,hy,by omega⟩
    · obtain ⟨hx,hy,hs⟩ := arc_pos hk
      apply (onRow hy).2
      rcases (onRow hx).1 h with h | ⟨rfl,h⟩
      · exact Or.inl h
      apply Or.inr
      refine ⟨rfl, le_of_not_gt ?_⟩
      intro bad
      obtain ⟨hu,hv,heq⟩ := arc_pos he
      change pos (H.paths k) u < pos (H.paths k) y at bad
      exact hne (Prod.ext (show x = u from pos_inj hx hu (by omega))
        (show y = v from pos_inj hy hv (by omega)))
  have cut := count_endpoints L F closed
  rw [hS,hT] at cut
  have hstart (i : Fin t) : F (H.paths i).start ↔ a ≤ i := by
    rw [onRow (y := (H.paths i).start) (List.head_mem (H.paths i).nonempty)]
    change (_ ∨ _) ↔ _
    constructor
    · rintro (h | ⟨rfl,_⟩)
      · exact h.le
      · exact le_rfl
    · intro h
      rcases lt_or_eq_of_le h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by simp [start_pos]⟩
  have hend (i : Fin t) : F (H.paths i).finish ↔ a < i := by
    rw [onRow (y := (H.paths i).finish) (List.getLast_mem (H.paths i).nonempty)]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨rfl,h⟩)
    · exact h
    · rw [finish_pos] at h
      obtain ⟨_,hv,heq⟩ := arc_pos he
      have hb : pos (H.paths i) v < _ := List.idxOf_lt_length_of_mem hv
      omega
  have compare (f : Fin t → α) (hf : ∀ i, f i ∈ (H.paths i).verts)
      (p : Fin t → Prop) [DecidablePred p] (hp : ∀ i, F (f i) ↔ p i) :
      ((Finset.univ.image f).filter F).card = (Finset.univ.filter p).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (show Function.Injective f from
      fun i j he => unique_row H (hf i) (he ▸ hf j))]
    simp_rw [hp]
  rw [Linkage.starts, Linkage.ends, compare (fun i => (H.paths i).start) (fun _ => List.head_mem _) _ hstart,
    compare (fun i => (H.paths i).finish) (fun _ => List.getLast_mem _) _ hend] at cut
  have strict : (Finset.univ.filter (fun i : Fin t => a < i)) ⊂
      (Finset.univ.filter (fun i => a ≤ i)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨(fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩), ?_⟩
    intro e
    have : a ∈ (Finset.univ.filter (fun i => a < i)) := e ▸ (by simp)
    simp at this
  exact (Finset.card_lt_card strict).not_ge cut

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

private theorem block_order [DecidableEq α] {p c q : ℕ} (P : Linkage D p) (Q : Linkage D c)
    (h : IsSegmentation P Q) (sub : Fin q ↪ Fin c) (r : Fin p) :
    ∃ e : Equiv.Perm (Fin q), ∀ i j, i < j →
      ∀ x ∈ (P.paths r).verts, x ∈ (Q.paths (sub (e i))).verts →
      ∀ y ∈ (P.paths r).verts, y ∈ (Q.paths (sub (e j))).verts →
        pos (P.paths r) x < pos (P.paths r) y := by
  classical
  obtain ⟨B,hB⟩ := h r
  choose d hd hbound using fun i => infix_offset (hB (sub i)).1
  let R := P.paths r
  have occupies (i : Fin q) {k : ℕ} (hk : d i ≤ k) (hk' : k < d i + (B.paths (sub i)).verts.length) :
      ∃ x ∈ (B.paths (sub i)).verts, pos R x = k := by
    let z : Fin (B.paths (sub i)).verts.length := ⟨k-d i, by omega⟩
    exact ⟨_, List.get_mem _ z, (hd i _ (List.get_mem _ z)).trans (by rw [pos_get]; dsimp [z]; omega)⟩
  have separate {i j : Fin q} (hne : i ≠ j) (hij : d i ≤ d j) :
      d i + (B.paths (sub i)).verts.length ≤ d j := by
    by_contra! hb
    obtain ⟨x,hx,hex⟩ := occupies i hij hb
    have hp := List.length_pos_iff.mpr (B.paths (sub j)).nonempty
    obtain ⟨y,hy,hey⟩ := occupies j (le_refl _) (by omega)
    have hxy : x = y := pos_inj ((hB _).1.sublist.subset hx) ((hB _).1.sublist.subset hy) (hex.trans hey.symm)
    exact B.disjoint (sub.injective.ne hne) hx (hxy ▸ hy)
  have hinj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have := separate hne hij.le
    have := List.length_pos_iff.mpr (B.paths (sub i)).nonempty
    omega
  obtain ⟨e,he⟩ := sortFn d hinj
  refine ⟨e, ?_⟩
  intro i j hij x hx hx' y hy hy'
  have hb := separate (e.injective.ne hij.ne) (he hij).le
  have hxB := (hB _).2.2 _ hx hx'
  have hyB := (hB _).2.2 _ hy hy'
  rw [hd _ _ hxB, hd _ _ hyB]
  have hlt : pos (B.paths (sub (e i))) x < _ := List.idxOf_lt_length_of_mem hxB
  omega

private theorem choose_ordered [DecidableEq α] {n q p c : ℕ} (P : Linkage D p) (Q : Linkage D c)
    (h : IsSegmentation P Q) (hp : Fintype.card (Equiv.Perm (Fin q)) * n ≤ p) (hc : q ≤ c) :
    ∃ rows : Fin n ↪ Fin p, ∃ cols : Fin q ↪ Fin c,
      Ordered (restrictL P rows) (restrictL Q cols) ∧ Meets (restrictL P rows) (restrictL Q cols) := by
  classical
  let sub := (Fin.castLEOrderEmb hc).toEmbedding
  choose e he using block_order P Q h sub
  obtain ⟨rows,σ,hσ⟩ := fiber e hp
  let cols := σ.toEmbedding.trans sub
  refine ⟨rows.toEmbedding,cols,?_,?_⟩
  · intro r
    simpa only [restrictL, cols, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      RelEmbedding.coe_toEmbedding, hσ] using he (rows r)
  · intro r j
    obtain ⟨B,hB⟩ := h (rows r)
    obtain ⟨x,hx,hy⟩ := (hB (cols j)).2.1
    exact ⟨x,(hB _).1.sublist.subset hx,hy⟩

private theorem arc_adj {G : Digraph α} {P : DirPath G} {x y} (h : P.toDirWalk.HasArc x y) :
    G.Adj x y := by
  classical
  obtain ⟨hx,hy,he⟩ := arc_pos h
  have hb : pos P y < P.verts.length := List.idxOf_lt_length_of_mem hy
  have hi : pos P x + 1 < P.verts.length := he ▸ hb
  have ha := List.isChain_iff_getElem.mp P.chain (pos P x) hi
  have ey : P.verts[pos P x + 1] = y := by
    trans P.verts[pos P y]
    · congr 1; omega
    · exact lookup hy
  simpa only [show P.verts[pos P x] = x from lookup hx, ey] using ha

private theorem linkage_le {n : ℕ} (P : Linkage D n) : P.arcGraph ≤ D :=
  fun _ _ ⟨_,h⟩ => arc_adj h

private def liftPath {G K : Digraph α} (h : G ≤ K) (P : DirPath G) : DirPath K :=
  ⟨⟨P.verts, P.nonempty, P.chain.imp (fun _ _ hab => h hab)⟩, P.nodup⟩

private theorem slice {G : Digraph α} (P : DirPath G) (a b : Fin P.verts.length) (hab : a ≤ b) :
    ∃ I : DirPath G, I.IsSubpath P ∧ I.start = P.verts.get a ∧ I.finish = P.verts.get b := by
  let l := (P.verts.drop a).take (b.val - a.val + 1)
  have len : l.length = b.val - a.val + 1 := by
    simp only [l,List.length_take,List.length_drop]
    omega
  have non : l ≠ [] := List.length_pos_iff.mp (by omega)
  have sub : l <:+: P.verts := ((P.verts.drop a).take_prefix _).isInfix.trans (P.verts.drop_suffix _).isInfix
  let I : DirPath G := ⟨⟨l,non,P.chain.infix sub⟩,sub.nodup P.nodup⟩
  refine ⟨I,sub,?_,?_⟩
  · change l.head non = _
    simp [List.head_eq_getElem, l, List.get_eq_getElem]
  · change l.getLast non = _
    simp only [List.getLast_eq_getElem, len, l, List.getElem_take, List.getElem_drop,
      List.get_eq_getElem]
    congr 1; omega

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

private def Route {n t : ℕ} (G : Digraph (Fin n)) (time : Fin n → ℕ)
    (ht : 0 < t) : Prop :=
  ∃ s : Fin t ↪ Fin n, (∀ i, time (s ⟨0,ht⟩) ≤ time (s i)) ∧ Stops G s

/-- Mark a root and then a set of vertices on a simple path. The approach to the
path may meet its first vertex. Only the selected vertices need be visited once. -/
private theorem route_on_path {n m : ℕ} (G : Digraph (Fin n)) (time : Fin n → ℕ)
    (root : Fin n) (f : Fin m ↪ Fin n) (hne : ∀ i, f i ≠ root)
    (early : ∀ i, time root ≤ time (f i))
    (P : DirPath G) (hmem : ∀ i, f i ∈ P.verts)
    (hr : root ∈ P.verts → root = P.start ∨ root = P.finish)
    (enter : ∀ F : Fin n → Prop, F root → F P.start →
      (∀ v, (∀ i, f i ≠ v) → F v) → Reach (within G F) root P.start) :
    Route G time (Nat.zero_lt_succ m) := by
  classical
  obtain ⟨e,he⟩ := sortFn (fun i => pos P (f i))
    (fun i j h => f.injective (pos_inj (hmem i) (hmem j) h))
  let g (i : Fin m) := f (e i)
  have mono : StrictMono (fun i => pos P (g i)) := he
  let s : Fin (m+1) → Fin n := Fin.cons root g
  have sz : s 0 = root := rfl
  have ss (i : Fin m) : s i.succ = g i := Fin.cons_succ ..
  have inj : Function.Injective s := by
    intro i j h
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · rename_i j; exact (hne (e j) (by simpa only [sz,ss] using h.symm)).elim
    · rename_i i; exact (hne (e i) (by simpa only [sz,ss] using h)).elim
    · rename_i i j
      exact congrArg Fin.succ (e.injective (f.injective ((ss i).symm.trans (h.trans (ss j)))))
  refine ⟨⟨s,inj⟩,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact early (e i)
  intro i j hij
  let F (v : Fin n) := ∀ k, s k = v → k = i ∨ k = j
  have yesI : F (s i) := fun k hk => Or.inl (inj hk)
  have yesJ : F (s j) := fun k hk => Or.inr (inj hk)
  suffices h : Reach (within G F) (s i) (s j) by
    obtain ⟨W,h₁,h₂,hw⟩ := path_of_within h yesI
    exact ⟨W,h₁,h₂,fun k hk => hw _ hk k rfl⟩
  induction j using Fin.cases with
  | zero => simp at hij
  | succ b =>
    induction i using Fin.cases with
    | zero =>
      have hb : b.val = 0 := by simpa using hij.symm
      have first {z} (hz : pos P (g z) ≤ pos P (g b)) : z = b :=
        Fin.ext (by have := mono.le_iff_le.mp hz; omega)
      have allowed (v : Fin n) (hv : v ∈ P.verts) (le : pos P v ≤ pos P (g b)) : F v := by
        intro k hk
        induction k using Fin.cases with
        | zero => exact Or.inl rfl
        | succ k =>
          have hg : g k = v := (ss k).symm.trans hk
          exact Or.inr (congrArg Fin.succ (first (hg ▸ le)))
      have hp0 : pos P P.start ≤ pos P (g b) := by simp [start_pos]
      have en := enter F yesI (allowed _ (List.head_mem _) hp0) (by
        intro v hv k hk
        induction k using Fin.cases with
        | zero => exact Or.inl rfl
        | succ k => exact (hv (e k) ((ss k).symm.trans hk)).elim)
      exact (ss b) ▸ en.trans (subreach P F (List.head_mem _) (hmem (e b)) hp0
        (fun v hv _ h => allowed v hv h))
    | succ a =>
      have hab : a.val + 1 = b.val := by simpa using hij
      have hab' : a < b := by omega
      rw [ss a,ss b]
      apply subreach P F (hmem (e a)) (hmem (e b)) (mono hab').le
      intro v hv h₁ h₂ k hk
      induction k using Fin.cases with
      | zero =>
        change root = v at hk
        subst v
        change pos P (g a) ≤ pos P root at h₁
        change pos P root ≤ pos P (g b) at h₂
        rcases hr hv with h | h
        · rw [h,start_pos] at h₁
          have := pos_inj (hmem (e a)) (List.head_mem P.nonempty)
            (show pos P (g a) = pos P P.start by rw [start_pos]; omega)
          exact (hne (e a) (this.trans h.symm)).elim
        · rw [h,finish_pos] at h₂
          have hb : pos P (g b) < _ := List.idxOf_lt_length_of_mem (hmem (e b))
          have := pos_inj (hmem (e b)) (List.getLast_mem P.nonempty)
            (show pos P (g b) = pos P P.finish by rw [finish_pos]; omega)
          exact (hne (e b) (this.trans h.symm)).elim
      | succ k =>
        have hg : g k = v := (ss k).symm.trans hk
        rw [← hg] at h₁ h₂
        have h₃ := mono.le_iff_le.mp h₁
        have h₄ := mono.le_iff_le.mp h₂
        rcases show k.val = a.val ∨ k.val = b.val by omega with h | h
        · exact Or.inl (congrArg Fin.succ (Fin.ext h))
        · exact Or.inr (congrArg Fin.succ (Fin.ext h))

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
  exact ⟨⟨P.verts,P.nonempty,List.isChain_iff_getElem.mpr (fun k hk => leU ⟨r,at_arc P k hk⟩)⟩,P.nodup⟩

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

private theorem prefix_piece [DecidableEq α] {U : Digraph α} {H : Linkage D t} {i : Fin t}
    (Q : DirPath U) (B : α → Prop) (hB : ∀ x ∈ Q.verts, B x)
    (a : Fin Q.verts.length) (ha : Q.verts.get a ∈ (H.paths i).verts)
    (clear : ∀ b : Fin Q.verts.length, b < a → ¬ H.UsesVertex (Q.verts.get b)) :
    ∃ g, Good U H i B g ∧ (g.mid ++ [g.dst]).head? = some Q.start := by
  let g : Crossing α := ⟨Q.start,Q.verts.take a.val,Q.verts.get a⟩
  have eq : g.mid ++ [g.dst] = Q.verts.take (a.val+1) := (List.take_succ_eq_append_getElem a.isLt).symm
  have sub : g.mid <+: Q.verts := Q.verts.take_prefix _
  have mem {v} (hv : v ∈ g.mid) : v ∈ Q.verts := sub.subset hv
  refine ⟨g,⟨ha,hB _ (List.get_mem ..),Q.nodup.sublist sub.sublist,?_,fun v hv => hB v (mem hv),
    eq ▸ Q.chain.take _⟩,?_⟩
  · intro v hv
    have le := (List.mem_take_iff_idxOf_lt (mem hv)).mp hv
    exact (lookup (mem hv)) ▸ clear ⟨_, List.idxOf_lt_length_of_mem (mem hv)⟩ le
  · rw [eq]
    have heads (l : List α) (n : ℕ) : (l.take (n+1)).head? = l.head? := by cases l <;> rfl
    exact (heads ..).trans (List.head?_eq_some_head Q.nonempty)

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

private theorem chunk_sub (L : List (List α)) {l : List α} (hl : l ∈ L) : l <:+: L.flatten := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hl
  exact ⟨a.flatten,b.flatten,by simp [List.append_assoc]⟩

private theorem chunk_pos [DecidableEq α] (L : List (List α)) (nd : L.flatten.Nodup)
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i < j)
    {x y : α} (hx : x ∈ L[i]) (hy : y ∈ L[j]) : L.flatten.idxOf x < L.flatten.idxOf y := by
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

/-- Position zero supplies the original prefix, interior positions supply bridges,
and the final position supplies the endpoint of the last row transfer. -/
private theorem crossing_pieces [DecidableEq α] {n c : ℕ} (ht : 0 < t)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (s : Fin t ↪ Fin n) (G : Digraph (Fin n)) (route : Stops G s)
    (e : Fin (t+1) → Fin (2*n+1) ↪o Fin c)
    (arcs : ∀ k z, G ≤ traceGraph A (C.paths (e k z)))
    (first : FirstHitsRow (C.paths (e 0 0)) (restrictL A s) ⟨0,ht⟩) :
    ∀ r : Fin (t+1), ∃ g : Crossing α,
      (∀ i : Fin t, i.val = r.val →
        Good (A.arcGraph ⊔ C.arcGraph) (restrictL A s) i (band A C (e r)) g) ∧
      (∀ i : Fin t, i.val+1 = r.val → g.src ∈ (A.paths (s i)).verts ∧ band A C (e r) g.src) ∧
      (r.val = 0 → (g.mid ++ [g.dst]).head? = some (C.paths (e 0 0)).start) ∧
      (0 < r.val → r.val < t → (g.src :: (g.mid ++ [g.dst])).IsChain (A.arcGraph ⊔ C.arcGraph).Adj) := by
  let U := A.arcGraph ⊔ C.arcGraph
  intro r
  by_cases h0 : r.val = 0
  · obtain rfl : r = 0 := Fin.ext h0
    obtain ⟨a,ha,clear⟩ := first
    let Q := inUnion C (U := U) le_sup_right (e 0 0)
    obtain ⟨g,hg,hh⟩ := prefix_piece Q (band A C (e 0))
      (fun x hx => Or.inl ⟨0,hx⟩) a ha clear
    exact ⟨g, fun i he => (show i = ⟨0,ht⟩ from Fin.ext he) ▸ hg,
      fun i he => by simp at he, fun _ => hh, fun h => (Nat.not_lt_zero _ h).elim⟩
  by_cases hr : r.val < t
  · let i : Fin t := ⟨r.val-1,by omega⟩
    let j : Fin t := ⟨r.val,hr⟩
    have hij : i.val+1 = j.val := by dsimp [i,j]; omega
    obtain ⟨P,hs,ht',hP⟩ := route i j hij
    obtain ⟨W,hw,hz,hW⟩ := bridge_walk A C ho meet s P hs ht' hP (e r) (arcs r)
    obtain ⟨g,hg,hx,hb,hf⟩ := clean_bridge (H := restrictL A s) (i := i) (j := j)
      (by intro he; have := congrArg Fin.val he; omega) (band A C (e r)) W hw hz hW
    refine ⟨g,fun k he => (show k = j from Fin.ext he) ▸ hg,?_,fun he => (h0 he).elim,fun _ _ => hf⟩
    intro k he
    exact (show k = i from Fin.ext (by dsimp [i]; omega)) ▸ ⟨hx,hb⟩
  · let i : Fin t := ⟨r.val-1,by omega⟩
    obtain ⟨x,hx,hx'⟩ := meet (s i) (e r 0)
    refine ⟨⟨x,[],x⟩,fun k he => (hr (he ▸ k.isLt)).elim,?_,fun he => (h0 he).elim,
      fun _ hh => (hr hh).elim⟩
    intro k he
    obtain rfl : k = i := Fin.ext (by dsimp [i]; omega)
    exact ⟨hx,Or.inl ⟨0,hx'⟩⟩

private theorem build_grid [DecidableEq α] {n c : ℕ} (ht : 0 < t)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (s : Fin t ↪ Fin n) (G : Digraph (Fin n)) (route : Stops G s)
    (e : Fin t → Fin (t+1) → Fin (2*n+1) ↪o Fin c)
    (sep : ∀ j k r l, j < k ∨ (j = k ∧ r < l) → ∀ a b, e j r a < e k l b)
    (arcs : ∀ j k z, G ≤ traceGraph A (C.paths (e j k z)))
    (first : ∀ j, FirstHitsRow (C.paths (e j 0 0)) (restrictL A s) ⟨0,ht⟩) :
    HasWholeRowGrid A C ht := by
  classical
  let U := A.arcGraph ⊔ C.arcGraph
  have leD : U ≤ D := sup_le (linkage_le A) (linkage_le C)
  let H := restrictL A s
  choose g good foot head step using fun j => crossing_pieces ht A C ho meet s G route (e j) (arcs j) (first j)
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
  have shared (i j) : IsIntersection (liftPath leD (I i j)) (H.paths i) (V.paths j) := by
    refine ⟨hI i j,subV i j,?_⟩
    intro v hv hV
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
  refine ⟨H,V,fun i j => liftPath leD (I i j),fun j => e j 0 0,fun i => ⟨s i,rfl⟩,
    (fun x y ⟨j,hj⟩ => arc_adj (P := W j) hj),?_,shared,up,right,?_,grid_minimal _ shared up⟩
  · intro j
    let i : Fin t := ⟨0,ht⟩
    have hlen := (subV i j).sublist.length_le
    have ne : (I i j).start ≠ (I i j).finish := by
      rw [hstart,hend]
      exact fun he => (ends_lt j i).ne (congrArg (pos (row i)) he)
    have h₂ : 2 ≤ (I i j).verts.length := by
      obtain ⟨mid,hmid⟩ := split_ends (I i j) ne
      rw [hmid]
      simp
    exact h₂.trans hlen
  · intro j
    refine ⟨?_,first j⟩
    let i : Fin t := ⟨0,ht⟩
    have hhead : (L j).head (by simp [L,ht.ne']) = chunk j i := by
      simp [L,List.head_eq_getElem,i]
    have hh : (L j).flatten.head? = (chunk j i).head? := by
      rw [List.head?_eq_some_head (non j),List.head?_eq_some_head (hne j i)]
      exact congrArg some ((List.head_flatten_eq_head_head (hl := non j)
        (hl' := by rw [hhead]; exact hne j i)).trans (by simp only [hhead]))
    have eq : (g j i.castSucc).mid ++ [(I i j).start] = (g j i.castSucc).mid ++ [(g j i.castSucc).dst] :=
      congrArg (fun x => (g j i.castSucc).mid ++ [x]) (hstart i j)
    exact Option.some.inj ((List.head?_eq_some_head (non j)).symm.trans (hh.trans
      ((chunk_head (I i j) _).trans ((congrArg List.head? eq).trans (head j i.castSucc rfl)))))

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

private abbrev Record (n t : ℕ) := (Fin t → Fin n) × (Fin n → Fin n → Bool)

private theorem realize_record [DecidableEq α] {n c : ℕ} (ht : 0 < t) (hn : 0 < n)
    (A : Linkage D n) (C : Linkage D c) (ho : Ordered A C) (meet : Meets A C)
    (cap : Fintype.card (Record n t) * ((t*(t+1))*(2*n+1)) ≤ c)
    (routes : ∀ j (T : Contacts A (C.paths j)), Route (traceGraph A (C.paths j))
      (fun k => (T.first k).val) ht) : HasWholeRowGrid A C ht := by
  classical
  let T (z : Fin c) := contacts A (C.paths z) (fun r => meet r z)
  choose s early steps using fun z => routes z (T z)
  let tag (z : Fin c) : Record n t := (s z, fun i j => decide ((traceGraph A (C.paths z)).Adj i j))
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,b,hf⟩ := fiber tag cap
  let e (j : Fin t) (r : Fin (t+1)) : Fin (2*n+1) ↪o Fin c := (block (block j r)).trans f
  let z₀ := e ⟨0,ht⟩ 0 0
  have record (j r a) : tag (e j r a) = tag z₀ := (hf _).trans (hf _).symm
  have marks (j r a i) : s (e j r a) i = s z₀ i := congrFun (congrArg Prod.fst (record j r a)) i
  apply build_grid ht A C ho meet (s z₀) (traceGraph A (C.paths z₀)) (steps z₀) e
  · intro j k r l h a b
    apply f.strictMono
    apply block_lt
    rcases h with h | ⟨rfl,h⟩
    · exact block_lt h r l
    · exact (block j).strictMono h
  · intro j r a x y hxy
    have he := congrFun (congrFun (congrArg Prod.snd (record j r a)) x) y
    exact of_decide_eq_true (he.trans (decide_eq_true hxy))
  · intro j
    let z := e j 0 0
    let r := s z₀ ⟨0,ht⟩
    refine ⟨(T z).first r,(T z).atFirst r,?_⟩
    rintro k hk ⟨i,hi⟩
    have h₁ := early z i
    simp only [show z = e j 0 0 from rfl, marks] at h₁
    have h₂ := ((T z).bounds (s z₀ i) k hi).1
    exact hk.not_ge (le_trans (show (T z).first r ≤ (T z).first (s z₀ i) from h₁) h₂)

private theorem expand_grid [DecidableEq α] {n q p c : ℕ} {ht : 0 < t}
    (P : Linkage D p) (Q : Linkage D c) (r : Fin n ↪ Fin p) (b : Fin q ↪ Fin c)
    (h : HasWholeRowGrid (restrictL P r) (restrictL Q b) ht) : HasWholeRowGrid P Q ht := by
  obtain ⟨H,V,I,f,hr,hV,hp,hi,hu,hl,hs,hm⟩ := h
  refine ⟨H,V,I,fun j => b (f j),?_,hV.trans (sup_le_sup ?_ ?_),hp,hi,hu,hl,hs,hm⟩
  · intro i
    obtain ⟨k,hk⟩ := hr i
    exact ⟨r k,hk⟩
  · rintro _ _ ⟨k,hk⟩; exact ⟨r k,hk⟩
  · rintro _ _ ⟨k,hk⟩; exact ⟨b k,hk⟩

end GroupOptimization.GridRows

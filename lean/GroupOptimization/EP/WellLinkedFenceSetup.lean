module

public import GroupOptimization.Statements.OrderedReturns
import GroupOptimization.Digraph.FenceClosure
import GroupOptimization.Digraph.ResidualOrdering
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Fin.Basic

/-!
# From a return linkage to ordered traversals

The two residual orders come from the same lexicographically minimal linkage.
The fence order locates clean rectangles and controls the outer pairings. The
column order separates contacts in the dense traversal selection.
-/

@[expose] public section

namespace GroupOptimization.OrderedReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure
open scoped Classical

universe v
variable {V : Type v} {D : Digraph V} {a c n r : ℕ}

/-- Take an indexed subfamily without changing its paths. -/
private def restrict {l m : ℕ} (U : Linkage D m) (e : Fin l ↪ Fin m) : Linkage D l :=
  ⟨fun i ↦ U.paths (e i), fun _ _ h ↦ U.disjoint (e.injective.ne h)⟩

private theorem subfamily_exists (R : Linkage D n) (hr : r ≤ n) :
    ∃ selected : Linkage D r, Subfamily selected R :=
  ⟨restrict R (Fin.castLEEmb hr), Fin.castLEEmb hr, fun _ ↦ rfl⟩

private theorem fullReturn_exists [DecidableEq V] (F : AlternatingFence D (6*n) (3*n))
    (linked : WellLinked D (F.cols.starts ∪ F.cols.ends)) : ∃ R, FullReturn F R := by
  classical
  let bot : Fin n ↪ Fin (3*n) :=
    ⟨fun i ↦ ⟨2*n+i.val, by omega⟩, fun _ _ e ↦ Fin.ext (by simpa using congrArg Fin.val e)⟩
  let top := Fin.castLEEmb (show n ≤ 3*n by omega)
  let S := (restrict F.cols bot).ends
  let T := (restrict F.cols top).starts
  have hS : S ⊆ F.cols.starts ∪ F.cols.ends := by
    rintro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (bot i)))
  have hT : T ⊆ F.cols.starts ∪ F.cols.ends := by
    rintro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (top i)))
  have cs : S.card = n := Linkage.card_ends _
  have ct : T.card = n := Linkage.card_starts _
  obtain ⟨U, hU⟩ := linked S T hS hT (cs.trans ct.symm)
  have ex : ∃ R : Linkage D n, R.starts = S ∧ R.ends = T :=
    cs ▸ (show ∃ R : Linkage D S.card, R.starts = S ∧ R.ends = T from ⟨U,hU⟩)
  obtain ⟨R, hs, ht⟩ := ex
  refine ⟨R, ?_, ?_⟩
  · rw [hs]
    ext x
    simp only [S, Linkage.ends, restrict, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, e⟩
      exact ⟨bot i, by change 2*n ≤ 2*n+i.val; omega, e⟩
    · rintro ⟨j, hj, e⟩
      let i : Fin n := ⟨j.val - 2*n, by omega⟩
      have eq : bot i = j := Fin.ext (by change 2*n+(j.val-2*n) = j.val; omega)
      exact ⟨i, eq ▸ e⟩
  · rw [ht]
    ext x
    simp only [T, Linkage.starts, restrict, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, e⟩
      exact ⟨top i, i.isLt, e⟩
    · rintro ⟨j, hj, e⟩
      exact ⟨⟨j.val, hj⟩, e⟩

private theorem minimize [Fintype V] [DecidableEq V] (F : AlternatingFence D a c)
    (sel : Linkage D r) : ∃ U, LexMinimum F sel U := by
  classical
  let E (P : Linkage D r) := P.starts = sel.starts ∧ P.ends = sel.ends ∧
    P.arcGraph ≤ F.arcGraph ⊔ sel.arcGraph
  let f (P : Linkage D r) := outsideArcs P F.arcGraph
  let j (P : Linkage D r) := outsideArcs P F.cols.arcGraph
  have e₁ : ∃ m, ∃ P, E P ∧ f P = m := ⟨_, sel, ⟨rfl, rfl, le_sup_right⟩, rfl⟩
  obtain ⟨P, hP, hPf⟩ := Nat.find_spec e₁
  have e₂ : ∃ m, ∃ Q, (E Q ∧ f Q = Nat.find e₁) ∧ j Q = m := ⟨_,P,⟨hP,hPf⟩,rfl⟩
  obtain ⟨U, ⟨hU, hf⟩, hj⟩ := Nat.find_spec e₂
  refine ⟨U, hU, fun Q hQ ↦ ⟨?_, ?_⟩⟩
  · exact hf.trans_le (Nat.find_min' e₁ ⟨Q,hQ,rfl⟩)
  · intro eq
    exact hj.trans_le (Nat.find_min' e₂ ⟨Q,⟨hQ,eq.symm.trans hf⟩,rfl⟩)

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

private theorem arcs_le (U : Linkage D r) : U.arcGraph ≤ D := by
  rintro x y ⟨i, h⟩
  exact arc_adj h

private def liftPath {G H : Digraph V} (P : DirPath G) (h : G ≤ H) : DirPath H :=
  ⟨⟨P.verts, P.nonempty, P.chain.imp (fun _ _ e ↦ h e)⟩, P.nodup⟩

private def liftLinkage {G H : Digraph V} (U : Linkage G r) (h : G ≤ H) : Linkage H r :=
  ⟨fun i ↦ liftPath (U.paths i) h, U.disjoint⟩

private noncomputable def outsideSet [Fintype V] (U : Linkage D r) (H : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun e ↦ U.arcGraph.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2

private theorem outside_sub [Fintype V] {U P : Linkage D r} {H K : Digraph V}
    (sub : P.arcGraph ≤ H ⊔ U.arcGraph) (h : H ≤ K) :
    outsideSet P K ⊆ outsideSet U K := by
  intro e he
  obtain ⟨p, absent⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub p).resolve_left (fun hh ↦ absent (h hh)), absent⟩

private theorem outside_lt [Fintype V] {U P : Linkage D r} {H : Digraph V} {x y : V}
    (sub : P.arcGraph ≤ H ⊔ U.arcGraph) (used : U.arcGraph.Adj x y)
    (outside : ¬ H.Adj x y) (deleted : ¬ P.arcGraph.Adj x y) :
    outsideArcs P H < outsideArcs U H := by
  apply Finset.card_lt_card (show outsideSet P H ⊂ outsideSet U H from ?_)
  refine ⟨outside_sub sub le_rfl, fun rev ↦ deleted ?_⟩
  have he : (x,y) ∈ outsideSet U H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,used,outside⟩
  exact (Finset.mem_filter.mp (rev he)).2.1

/-- A linkage surviving an arc deletion would use a strict subset of the old arcs outside
the chosen base. For the column base it can only decrease the primary cost as well. -/
private theorem bothOrderings [Fintype V] [DecidableEq V] {F : AlternatingFence D a c}
    {sel U : Linkage D r} (hm : LexMinimum F sel U) :
    ∃ bF bJ, IsOrdering U F.arcGraph bF ∧ IsOrdering U F.cols.arcGraph bJ := by
  classical
  have fd : F.arcGraph ≤ D := sup_le (arcs_le F.rows) (arcs_le F.cols)
  have rel (H : Digraph V) (hf : H ≤ F.arcGraph) (choice : H = F.arcGraph ∨ H = F.cols.arcGraph) :
      RelMinimal U H := by
    rintro x y used outside ⟨L,hS,hT⟩
    have inc : deleteArc (H ⊔ U.arcGraph) x y ≤ H ⊔ U.arcGraph := fun _ _ e ↦ e.1
    let P := liftLinkage L (inc.trans (sup_le (hf.trans fd) (arcs_le U)))
    have d : P.arcGraph ≤ deleteArc (H ⊔ U.arcGraph) x y := arcs_le L
    have sub := d.trans inc
    have fsub := outside_sub sub hf
    have cost : outsideArcs P F.arcGraph ≤ outsideArcs U F.arcGraph := Finset.card_le_card fsub
    have drop := outside_lt sub used outside (fun hp ↦ (d hp).2 rfl)
    have cmp := hm.2 P ⟨hS.trans hm.1.1, hT.trans hm.1.2.1,
      sub.trans (sup_le (hf.trans le_sup_left) hm.1.2.2)⟩
    rcases choice with rfl | rfl
    · exact drop.not_ge cmp.1
    · exact drop.not_ge (cmp.2 (le_antisymm cmp.1 cost))
  obtain ⟨bF,hF⟩ := residualOrdering D r U F.arcGraph fd (rel _ le_rfl (Or.inl rfl))
  obtain ⟨bJ,hJ⟩ := residualOrdering D r U F.cols.arcGraph (arcs_le _)
    (rel _ le_sup_right (Or.inr rfl))
  exact ⟨bF,bJ,hF,hJ⟩

private theorem median_exists {c : ℕ} (hc : 0 < c) (f : Fin c → ℤ) :
    ∃ m, LowerMedian f m := by
  classical
  let vals := Finset.univ.image f
  have ne : vals.Nonempty := ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ (⟨0,hc⟩ : Fin c))⟩
  let sufficient (z : ℤ) := c ≤ 2 * (Finset.univ.filter fun j ↦ f j ≤ z).card
  have qual : (vals.filter sufficient).Nonempty := by
    refine ⟨vals.max' ne,Finset.mem_filter.mpr ⟨vals.max'_mem ne,?_⟩⟩
    have all (j : Fin c) : f j ≤ vals.max' ne :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [sufficient,all]
    omega
  let m := (vals.filter sufficient).min' qual
  have hm := (Finset.mem_filter.mp ((vals.filter sufficient).min'_mem qual)).2
  refine ⟨m,?_,hm⟩
  by_contra! fail
  let smaller := vals.filter (· < m)
  by_cases empty : smaller.Nonempty
  · let z := smaller.max' empty
    have hz := Finset.mem_filter.mp (smaller.max'_mem empty)
    have sub : (Finset.univ.filter fun j ↦ f j < m) ⊆
        (Finset.univ.filter fun j ↦ f j ≤ z) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.le_max' smaller (f j)
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j),
          (Finset.mem_filter.mp hj).2⟩)⟩
    have sz : sufficient z := fail.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
    exact hz.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz.1,sz⟩))
  · have none (j : Fin c) : ¬ f j < m := fun hj ↦ empty
      ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩⟩
    simp [none] at fail
    omega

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

private theorem bad_all [Fintype V] [DecidableEq V] {b : V ⊕ V → ℤ} {l m : ℕ}
    (med : Fin l → ℤ) (L : Linkage D m) (bound : ∀ z, (residualCut b z).card ≤ r) :
    (Finset.univ.filter fun i ↦ ¬ Clean b med (L.paths i)).card ≤ 2*l*r := by
  classical
  let cuts (i : Fin l) := residualCut b (med i) ∪ residualCut b (med i - 1)
  let X := Finset.univ.biUnion cuts
  have small : X.card ≤ l*(r+r) := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ cuts (r+r) (fun i _ ↦
        (Finset.card_union_le ..).trans (Nat.add_le_add (bound _) (bound _)))
  have sub : (Finset.univ.filter fun i ↦ ¬ Clean b med (L.paths i)) ⊆
      Finset.univ.filter fun i ↦ ¬ (L.paths i).toDirWalk.Avoids X := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hx ↦ (Finset.mem_filter.mp hi).2 ?_⟩
    intro j
    have avoid (v) (hv : v ∈ (L.paths i).verts) : v ∉ cuts j := fun hh ↦
      hx v hv (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hh⟩)
    exact ⟨fun v hv hh ↦ avoid v hv (Finset.mem_union_left _ hh),
      fun v hv hh ↦ avoid v hv (Finset.mem_union_right _ hh)⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := bad_paths L X
    _ ≤ _ := small
    _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]; omega

/-- Among e+1 disjoint intervals of length d at least one misses e forbidden indices. -/
private theorem clean_block {m e o d : ℕ} (P : Fin m → Prop)
    (bad : (Finset.univ.filter fun i ↦ ¬ P i).card ≤ e) :
    ∃ t, o ≤ t ∧ t+d ≤ o+(e+1)*d ∧ ∀ j : Fin m, j.val ∈ Set.Ico t (t+d) → P j := by
  classical
  by_contra! fail
  have chooseBad (i : Fin (e+1)) : ∃ j : Fin m,
      j.val ∈ Set.Ico (o+i.val*d) (o+(i.val+1)*d) ∧ ¬ P j := by
    have le := Nat.mul_le_mul_right d (show i.val+1 ≤ e+1 by omega)
    obtain ⟨j,hj,hp⟩ := fail (o+i.val*d) (by omega) (by rw [Nat.add_mul] at le; omega)
    exact ⟨j, ⟨hj.1, by simpa [Nat.add_mul,Nat.add_assoc] using hj.2⟩, hp⟩
  choose f hf hbad using chooseBad
  have inj : Function.Injective f := by
    have strict {i j : Fin (e+1)} (h : i < j) : (f i).val < (f j).val := by
      have le := Nat.mul_le_mul_right d (show i.val+1 ≤ j.val from h)
      exact (hf i).2.trans_le ((Nat.add_le_add_left le o).trans (hf j).1)
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((strict h).ne (congrArg Fin.val eq)).elim
    · exact h
    · exact ((strict h).ne (congrArg Fin.val eq.symm)).elim
  have sub : Finset.univ.image f ⊆ Finset.univ.filter fun j ↦ ¬ P j := by
    rintro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad i⟩
  have size := (Finset.card_le_card sub).trans bad
  simp [Finset.card_image_of_injective _ inj] at size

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

private theorem on_bounds [DecidableEq V] {I P : DirPath D} (sub : I.IsSubpath P)
    {x : V} (hx : x ∈ I.verts) : pos P I.start ≤ pos P x ∧ pos P x ≤ pos P I.finish := by
  obtain ⟨d,hh,_⟩ := infix_offset sub
  rw [hh _ (start_mem I),hh _ hx,hh _ (finish_mem I),start_pos,finish_pos]
  have := List.idxOf_lt_length_of_mem hx
  change I.verts.idxOf x < I.verts.length at this
  unfold pos
  omega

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

private theorem on_col {F : AlternatingFence D a c} {i : Fin a} {j : Fin c} {x : V}
    (hx : x ∈ (F.contact i j).verts) : x ∈ (F.cols.paths j).verts :=
  (F.onCol i j).sublist.subset hx

private theorem on_row {F : AlternatingFence D a c} {i : Fin a} {j : Fin c} {x : V}
    (hx : x ∈ (F.contact i j).verts) : x ∈ (F.rows.paths i).verts :=
  (F.onRow i j).sublist.subset hx

private theorem stable_col [DecidableEq V] {F : AlternatingFence D a c} {p : V → Prop}
    {j : Fin c} {i l : Fin a} (hil : i < l) (hp : Stable (F.cols.paths j) p)
    {x y : V} (hx : x ∈ (F.contact i j).verts) (hy : y ∈ (F.contact l j).verts) : p x → p y :=
  hp (on_col hx) (on_col hy) (ordered_pos (F.colOrder j i l hil) (on_col hx) (on_col hy) hx hy).le

/-- Transfer from any intact column to any other, using the appropriate one of two
consecutive intact rows between the endpoint rows. -/
private theorem transfer [DecidableEq V] {F : AlternatingFence D a c} {p : V → Prop}
    {i l : Fin a} {o : ℕ} (above : i.val < o) (below : o+1 < l.val)
    (rows : ∀ t : Fin a, o ≤ t.val → t.val ≤ o+1 → Stable (F.rows.paths t) p)
    {j k : Fin c} (sj : Stable (F.cols.paths j) p) (sk : Stable (F.cols.paths k) p)
    {x y : V} (hx : x ∈ (F.contact i j).verts) (hy : y ∈ (F.contact l k).verts) : p x → p y := by
  by_cases same : j=k
  · subst k
    exact stable_col (by change i.val < l.val; omega) sj hx hy
  let parity : ℕ := if j < k then 0 else 1
  let t : Fin a := ⟨if o%2 = parity then o else o+1, by split <;> omega⟩
  have range : o ≤ t.val ∧ t.val ≤ o+1 := by dsimp [t]; split <;> omega
  have par : t.val%2 = parity := by
    have : parity < 2 := by unfold parity; split <;> decide
    dsimp [t]; split <;> omega
  let I := F.contact t j
  let J := F.contact t k
  have ord : PrecedesOn (F.rows.paths t) I J := by
    rcases lt_or_gt_of_ne same with h|h
    · have he : t.val%2 = 0 := par.trans (ite_eq_left h)
      simpa only [he, ite_true] using F.rowOrder t j k h
    · have he : t.val%2 ≠ 0 := by rw [par, show parity=1 from ite_eq_right h.not_gt]; decide
      simpa only [he,ite_false] using F.rowOrder t k j h
  have hi := start_mem I
  have hj := start_mem J
  exact fun hp ↦ stable_col (show t<l by change t.val<l.val; omega) sk hj hy
    (rows t range.1 range.2 (on_row hi) (on_row hj)
      (ordered_pos ord (on_row hi) (on_row hj) hi hj).le
      (stable_col (show i<t by change i.val<t.val; omega) sj hx hi hp))

private theorem median_marks [DecidableEq V] {c : ℕ} (U : Linkage D c) {f : Fin c → ℤ} {m : ℤ}
    (hm : LowerMedian f m) (X : Finset V) (hsize : 2*X.card < c) :
    (∃ j, (U.paths j).toDirWalk.Avoids X ∧ f j ≤ m) ∧
    (∃ j, (U.paths j).toDirWalk.Avoids X ∧ m ≤ f j) := by
  classical
  have find (P : Fin c → Prop) [DecidablePred P] (many : X.card < (Finset.univ.filter P).card) :
      ∃ j, (U.paths j).toDirWalk.Avoids X ∧ P j := by
    obtain ⟨j,hj,good⟩ := Finset.exists_mem_notMem_of_card_lt_card ((bad_paths U X).trans_lt many)
    exact ⟨j, by simpa using good, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨hl,hr⟩ := hm
  refine ⟨find _ (Nat.lt_of_mul_lt_mul_left (hsize.trans_le hr)),find _ ?_⟩
  have parts := (Finset.univ : Finset (Fin c)).card_filter_add_card_filter_not (fun j ↦ f j < m)
  simp only [not_lt,Finset.card_univ,Fintype.card_fin] at parts
  exact (show ∀ x l h : ℕ, 2*x<c → 2*l<c → l+h=c → x<h by omega) _ _ _ hsize hl parts

private theorem hull_bounds [DecidableEq V] {d : V → ℤ} {low high : ℤ} {P : DirPath D} {A : Set V}
    (upper : Stable P (fun v ↦ d v ≤ high)) (lower : Stable P (fun v ↦ d v ≤ low-1))
    (meet : ∀ x ∈ P.verts, x ∈ A → d x ∈ Set.Icc low high) :
    contactHull P A ⊆ d ⁻¹' Set.Icc low high := by
  rintro x ⟨a,i,b,ha,hb,ac,rfl,bc⟩
  have get (t : Fin P.verts.length) := P.verts.get_mem t
  have up := upper (get a) (get i) (by rwa [pos_get,pos_get]) (meet _ (get a) ac).2
  refine ⟨?_,up⟩
  by_contra! h
  have late := lower (get i) (get b) (by rwa [pos_get,pos_get]) (show d _ ≤ low-1 by omega)
  have := (meet _ (get b) bc).1
  omega

private def gapLength (r e height : ℕ) := 2*(2*r+4) + 1 + (e+1)*(height+4)

/-- Use a clean run of height four greater than requested in each gap. The two extra
rows at either end allow a transfer of either orientation at the relevant median cutoff. -/
private theorem samples_exists [Fintype V] [DecidableEq V]
    {F : AlternatingFence D a c} {U : Linkage D r} {b : V ⊕ V → ℤ} (ho : IsOrdering U F.arcGraph b)
    (N height width : ℕ) (half : 2*r < c)
    (colsFit : (2*(2*N+4)*r+1)*width ≤ c)
    (rowsFit : (2*N+4)*gapLength r (2*(2*N+4)*r) height ≤ a) :
    Nonempty (Samples F b r N height width) := by
  classical
  let e := 2*(2*N+4)*r
  let step := gapLength r e height
  have hs : 0 < step := by dsimp [step,gapLength]; omega
  let sample : Fin (2*N+4) ↪o Fin a := OrderEmbedding.ofStrictMono
    (fun i ↦ (⟨i.val*step, (Nat.mul_lt_mul_of_pos_right i.isLt hs).trans_le rowsFit⟩ : Fin a))
    (fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right hij hs)
  let mark i j := (F.contact (sample i) j).start
  have contact (i j) : mark i j ∈ (F.contact (sample i) j).verts := start_mem _
  choose med hmed using fun i ↦ median_exists (show 0<c by omega) (fun j ↦ residualTime b (mark i j))
  have budget (z) := (ho.2.2 z).1
  have br := bad_all med F.rows budget
  have bc := bad_all med F.cols budget
  obtain ⟨col,_,hcol,cc⟩ := clean_block (e := e) (o := 0) (d := width) _ bc
  have cfit : col+width ≤ c := hcol.trans (by simpa using colsFit)
  let offset (i : Fin (2*N+3)) := (sample i.castSucc).val + 1 + (2*r+4)
  choose t ht hts rc using fun i ↦ clean_block (e := e) (o := offset i) (d := height+4) _ br
  have lim (i : Fin (2*N+3)) : t i + (height+4) + (2*r+4) ≤ (sample i.succ).val := by
    have h := hts i
    change t i + (height+4) ≤ i.val*step + 1 + (2*r+4) + (e+1)*(height+4) at h
    change _ ≤ (i.val+1)*step
    rw [Nat.add_mul,Nat.one_mul]
    dsimp [step,gapLength] at *
    omega
  have rstable {z} (k : Fin a) (avoid : (F.rows.paths k).toDirWalk.Avoids (residualCut b z)) :=
    stable_of_avoids ho (F.rows.paths k) (fun h ↦ Or.inl ⟨k,h⟩) avoid
  have cstable {z} (j : Fin c) (avoid : (F.cols.paths j).toDirWalk.Avoids (residualCut b z)) :=
    stable_of_avoids ho (F.cols.paths j) (fun h ↦ Or.inr ⟨j,h⟩) avoid
  have cap (z) : 2*(residualCut b z).card < c := (Nat.mul_le_mul_left 2 (budget z)).trans_lt half
  have cross (i : Fin (2*N+3)) (idx : Fin (2*N+4)) (z : ℤ)
      (cut : z = med idx ∨ z = med idx - 1) {i₀ i₁ : Fin a} {o : ℕ}
      (ha : i₀.val < o) (hb : o+1 < i₁.val) (hc : t i ≤ o) (hd : o+1 < t i + (height+4))
      {j k : Fin c} (aj : (F.cols.paths j).toDirWalk.Avoids (residualCut b z))
      (ak : (F.cols.paths k).toDirWalk.Avoids (residualCut b z)) {x y : V}
      (hx : x ∈ (F.contact i₀ j).verts) (hy : y ∈ (F.contact i₁ k).verts) :
      residualTime b x ≤ z → residualTime b y ≤ z := by
    apply transfer ha hb _ (cstable _ aj) (cstable _ ak) hx hy
    intro q h₁ h₂
    have clean := rc i q (show q.val ∈ Set.Ico (t i) (t i + (height+4)) from
      ⟨hc.trans h₁,h₂.trans_lt hd⟩) idx
    rcases cut with rfl|rfl
    · exact rstable _ clean.1
    · exact rstable _ clean.2
  have earlier (i : Fin (2*N+3)) : (sample i.castSucc).val < t i := by
    have h := ht i; dsimp [offset] at h; omega
  have desc (i : Fin (2*N+3)) : med i.succ ≤ med i.castSucc := by
    let z := med i.castSucc
    obtain ⟨j,aj,hj⟩ := (median_marks F.cols (hmed i.castSucc) _ (cap z)).1
    obtain ⟨k,ak,hk⟩ := (median_marks F.cols (hmed i.succ) _ (cap z)).2
    exact hk.trans (cross i i.castSucc z (Or.inl rfl) (earlier i) (by have := lim i; omega)
      le_rfl (by omega) aj ak (contact ..) (contact ..) hj)
  let row (i : Fin (2*N+3)) := t i+2
  have cleanRow (i) (q : Fin a) (hq : q.val ∈ Set.Ico (row i) (row i+height)) :
      Clean b med (F.rows.paths q) := by
    apply rc i q
    obtain ⟨h₁,h₂⟩ := hq
    dsimp [row] at h₁ h₂
    exact ⟨by omega,by omega⟩
  refine ⟨⟨sample, mark, contact, med, hmed, Fin.antitone_iff_succ_le.mpr desc, br, bc,
    col, cfit, cc, row, fun i ↦ (ht i).trans (Nat.le_add_right ..), fun i ↦ ?_, cleanRow,
    fun i ↦ ?_, fun j ↦ ⟨2*j.val,by omega⟩, fun _ ↦ rfl⟩⟩
  · have := lim i; dsimp [row]; omega
  · obtain ⟨j,aj,hj⟩ := (median_marks F.cols (hmed i.castSucc) _ (cap (med i.castSucc))).1
    obtain ⟨k,ak,hk⟩ := (median_marks F.cols (hmed i.succ) _ (cap (med i.succ-1))).2
    have cell (q : Fin a) (l : Fin c) (hq : q.val ∈ Set.Ico (row i) (row i+height))
        (hl : l.val ∈ Set.Ico col (col+width)) {x : V} (hx : x ∈ (F.contact q l).verts) :
        residualTime b x ∈ Set.Icc (med i.succ) (med i.castSucc) := by
      obtain ⟨top,bot⟩ := hq
      dsimp [row] at top bot
      constructor
      · by_contra! no
        have endLow := cross i i.succ (med i.succ-1) (Or.inr rfl)
          (i₁ := sample i.succ) (o := t i+2+height) bot (by have := lim i; omega) (by omega) (by omega)
          (cc l hl i.succ).2 ak hx (contact ..) (show residualTime b x ≤ med i.succ-1 by omega)
        omega
      · exact cross i i.castSucc (med i.castSucc) (Or.inl rfl) (earlier i) (by omega)
          le_rfl (by omega) aj (cc l hl i.castSucc).1 (contact ..) hx hj
    rintro x (⟨q,hq,hx⟩ | ⟨l,hl,hx⟩)
    · refine hull_bounds (rstable _ (cleanRow i q hq i.castSucc).1)
        (rstable _ (cleanRow i q hq i.succ).2) ?_ hx
      rintro y hy ⟨l,hl,hcoly⟩
      exact cell q l hq hl (F.allCommon q l y hy hcoly)
    · refine hull_bounds (cstable _ (cc l hl i.castSucc).1)
        (cstable _ (cc l hl i.succ).2) ?_ hx
      rintro y hy ⟨q,hq,hrowy⟩
      exact cell q l hq hl (F.allCommon q l y hrowy hy)

private theorem contracts_iso {W : Type*} {K : Digraph W} {X : Type v} {G : Digraph X}
    (c : ButterflyContractsTo K G) {Y : Type v} {H : Digraph Y} (e : G.Adj ≃r H.Adj) :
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

private theorem minor_embed {X Y : Type v} {W : Type*} {G : Digraph X} {H : Digraph Y}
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

private theorem subfamily_data {l m : ℕ} [DecidableEq V] {A : Linkage D l} {B : Linkage D m}
    (sub : Subfamily A B) : A.starts ⊆ B.starts ∧ A.ends ⊆ B.ends ∧ A.arcGraph ≤ B.arcGraph := by
  obtain ⟨e, he⟩ := sub
  refine ⟨?_,?_,?_⟩
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro x y ⟨i,hi⟩
    exact ⟨e i,he i ▸ hi⟩

private theorem full_ends [DecidableEq V] {F : AlternatingFence D (6*n) (3*n)} {R : Linkage D n}
    (hR : FullReturn F R) : R.starts ⊆ F.cols.ends ∧ R.ends ⊆ F.cols.starts := by
  rw [hR.1,hR.2]
  exact ⟨Finset.image_subset_image (Finset.filter_subset ..),
    Finset.image_subset_image (Finset.filter_subset ..)⟩

private theorem arc_at_target {m : ℕ} (B : Linkage D m) {x y : V} (h : B.arcGraph.Adj x y) :
    B.UsesVertex y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, List.mem_of_mem_tail (List.of_mem_zip hi).2⟩

private theorem lift_minor [DecidableEq V] {F : AlternatingFence D a c} {R : Linkage D n}
    {s : ℕ} {A : Linkage D s} {k : ℕ}
    (hs : A.starts ⊆ R.starts) (sub : A.arcGraph ≤ F.arcGraph ⊔ R.arcGraph)
    (m : HasButterflyMinor (F.withReturns fun i ↦ (A.paths i).toDirWalk) (CylindricalGrid k)) :
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  have inc (v : V) : (F.UsesVertex v ∨ A.UsesVertex v) → F.UsesVertex v ∨ R.UsesVertex v := by
    rintro (h|⟨i,h⟩)
    · exact Or.inl h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    cases j with
    | zero =>
      have hmem := hs (Finset.mem_image_of_mem (fun l ↦ (A.paths l).start) (Finset.mem_univ i))
      obtain ⟨l,_,he⟩ := Finset.mem_image.mp hmem
      right
      refine ⟨l,?_⟩
      simpa [he,DirWalk.start,List.head_eq_getElem] using
        (show (A.paths i).start ∈ (R.paths l).verts from he ▸ start_mem _)
    | succ j =>
      rcases sub (show A.arcGraph.Adj _ _ from ⟨i, at_arc _ j hj⟩) with (h|h)|h
      · exact Or.inl (Or.inl (arc_at_target _ h))
      · exact Or.inl (Or.inr (arc_at_target _ h))
      · exact Or.inr (arc_at_target _ h)
  let f : {v // F.UsesVertex v ∨ A.UsesVertex v} ↪ {v // F.UsesVertex v ∨ R.UsesVertex v} :=
    ⟨fun x ↦ ⟨x.val,inc x.val x.property⟩, fun _ _ eq ↦ Subtype.ext (congrArg
      (fun y : {v // F.UsesVertex v ∨ R.UsesVertex v} ↦ y.val) eq)⟩
  apply minor_embed f _ m
  rintro x y (h|h)
  · exact Or.inl h
  · exact sub h

private abbrev BoxClosure (F : AlternatingFence D a c) (k s : ℕ) [DecidableEq V] :=
  ∀ (box : BoxIndex) (A : Linkage D s), Buffered box a c s → A.starts ⊆ F.cols.ends →
    A.ends ⊆ F.cols.starts → (∀ x, A.UsesVertex x → x ∉ CroppedBox F s box.row box.col) →
    HasButterflyMinor (F.withReturns fun i ↦ (A.paths i).toDirWalk) (CylindricalGrid k)

private theorem close_of_avoiders [Fintype V] [DecidableEq V] {s k : ℕ}
    {F : AlternatingFence D (6*n) (3*n)} {R : Linkage D n} {sel U : Linkage D r}
    (hR : FullReturn F R) (selected : Subfamily sel R) (hm : LexMinimum F sel U)
    (close : BoxClosure F k s) {box : BoxIndex} (hb : Buffered box (6*n) (3*n) s)
    (ha : s ≤ avoiders F U s box) : ClosedBox F R U k s box := by
  classical
  let ok := Finset.univ.filter fun i ↦ ∀ x ∈ (U.paths i).verts, x ∉ CroppedBox F s box.row box.col
  have eq : ok.card = avoiders F U s box := by unfold ok avoiders; congr 1; ext i; simp
  obtain ⟨K,sub,hK⟩ := Finset.exists_subset_card_eq (ha.trans_eq eq.symm)
  let e := (K.orderEmbOfFin hK).toEmbedding
  let A := restrict U e
  have subA : Subfamily A U := ⟨e,fun _ ↦ rfl⟩
  have miss (x) : A.UsesVertex x → x ∉ CroppedBox F s box.row box.col := by
    rintro ⟨i,hi⟩
    exact (Finset.mem_filter.mp (sub (K.orderEmbOfFin_mem hK i))).2 x hi
  obtain ⟨As,Ae,Ag⟩ := subfamily_data subA
  obtain ⟨ss,se,sg⟩ := subfamily_data selected
  have starts := As.trans (hm.1.1 ▸ ss)
  have ends := Ae.trans (hm.1.2.1 ▸ se)
  have hc := close box A hb (starts.trans (full_ends hR).1) (ends.trans (full_ends hR).2) miss
  exact ⟨hb,A,subA,miss,hc,lift_minor starts (Ag.trans (hm.1.2.2.trans (sup_le_sup_left sg _))) hc⟩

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

private noncomputable def firstVertex [DecidableEq V] (P : DirPath D) (Z : Set V) : V :=
  if h : Hits P Z then P.verts.get (extremePositions P Z h).choose else P.start

private theorem first_spec [DecidableEq V] {P : DirPath D} {Z : Set V} (h : Hits P Z) :
    firstVertex P Z ∈ P.verts ∧ firstVertex P Z ∈ Z ∧
      ∀ x ∈ P.verts, x ∈ Z → pos P (firstVertex P Z) ≤ pos P x := by
  rw [firstVertex,dite_eq_left h]
  obtain ⟨_,ha,_,bound⟩ := (extremePositions P Z h).choose_spec
  refine ⟨List.get_mem .., ha, fun x hx hz ↦ ?_⟩
  rw [pos_get]
  exact (bound ⟨pos P x,List.idxOf_lt_length_of_mem hx⟩ ((lookup hx).symm ▸ hz)).1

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

private theorem hull_mono {P : DirPath D} {T T' : Set V} (sub : T ⊆ T') :
    contactHull P T ⊆ contactHull P T' := by
  rintro _ ⟨a,i,b,la,lb,ha,e,hb⟩
  exact ⟨a,i,b,la,lb,sub ha,e,sub hb⟩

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

private abbrev Strip (P : DirPath D) {m : ℕ} (L : Linkage D m) (o d : ℕ) :=
  contactHull P (blockVertices L o d)

private abbrev Before [DecidableEq V] (P : DirPath D) {m : ℕ} (L : Linkage D m) (i j : Fin m) :=
  ∀ ⦃x y⦄, x ∈ P.verts → x ∈ (L.paths i).verts → y ∈ P.verts → y ∈ (L.paths j).verts →
    pos P x < pos P y

private abbrev Sweeps [DecidableEq V] (P : DirPath D) {m : ℕ} (L : Linkage D m) :=
  (∀ i j, i < j → Before P L i j) ∨ (∀ i j, i < j → Before P L j i)

private theorem row_sweeps [DecidableEq V] (F : AlternatingFence D a c) (i : Fin a) :
    Sweeps (F.rows.paths i) F.cols := by
  by_cases par : i.val%2=0
  · left
    intro j k hj x y hx hxc hy hyc
    exact ordered_pos (by simpa [par] using F.rowOrder i j k hj) hx hy
      (F.allCommon _ _ _ hx hxc) (F.allCommon _ _ _ hy hyc)
  · right
    intro j k hj x y hx hxc hy hyc
    exact ordered_pos (by simpa [par] using F.rowOrder i j k hj) hx hy
      (F.allCommon _ _ _ hx hxc) (F.allCommon _ _ _ hy hyc)

private theorem col_sweeps [DecidableEq V] (F : AlternatingFence D a c) (j : Fin c) :
    Sweeps (F.cols.paths j) F.rows := by
  left
  intro i k hi x y hx hxr hy hyr
  exact ordered_pos (F.colOrder j i k hi) hx hy (F.allCommon _ _ _ hxr hx) (F.allCommon _ _ _ hyr hy)

private theorem strip_index [DecidableEq V] {m o d : ℕ} {P : DirPath D} {L : Linkage D m}
    (ord : Sweeps P L) {i : Fin m} {x : V} (hx : x ∈ Strip P L o d) (hi : x ∈ (L.paths i).verts) :
    i.val ∈ Set.Ico o (o+d) := by
  obtain ⟨hp,⟨y,hy,⟨j,hj,hyl⟩,py⟩,z,hz,⟨k,hk,hzl⟩,pz⟩ := hull_iff.mp hx
  obtain ⟨jl,jr⟩ := hj
  obtain ⟨kl,kr⟩ := hk
  constructor
  · by_contra! h
    rcases ord with h₀|h₀
    · exact (h₀ i j (show i.val < j.val by omega) hp hi hy hyl).not_ge py
    · exact (h₀ i k (show i.val < k.val by omega) hz hzl hp hi).not_ge pz
  · by_contra! h
    rcases ord with h₀|h₀
    · exact (h₀ k i (show k.val < i.val by omega) hz hzl hp hi).not_ge pz
    · exact (h₀ j i (show j.val < i.val by omega) hp hi hy hyl).not_ge py

private theorem disjoint_strips [DecidableEq V] {m o d t q : ℕ} {P : DirPath D} {L : Linkage D m}
    (ord : Sweeps P L) (sep : o+d ≤ t) : Disjoint (Strip P L o d) (Strip P L t q) := by
  apply Set.disjoint_left.mpr
  intro x left right
  obtain ⟨_,⟨a,ha,⟨i,hi,hai⟩,pa⟩,b,hb,⟨j,hj,hbj⟩,pb⟩ := hull_iff.mp left
  obtain ⟨_,⟨c,hc,⟨k,hk,hck⟩,pc⟩,d',hd,⟨l,hl,hdl⟩,pd⟩ := hull_iff.mp right
  rcases ord with hr|hr
  · exact (hr j k (hj.2.trans_le (sep.trans hk.1)) hb hbj hc hck).not_ge (pc.trans pb)
  · exact (hr i l (hi.2.trans_le (sep.trans hl.1)) hd hdl ha hai).not_ge (pa.trans pd)

private theorem rect_on_row [DecidableEq V] {F : AlternatingFence D a c} {x : V} {i : Fin a}
    {o t h w : ℕ} (hx : x ∈ Rectangle F o t h w) (hi : x ∈ (F.rows.paths i).verts) :
    i.val ∈ Set.Ico o (o+h) ∧ x ∈ Strip (F.rows.paths i) F.cols t w := by
  rcases hx with ⟨k,hk,hx⟩ | ⟨j,hj,hx⟩
  · obtain rfl := unique_row F.rows hi (hull_iff.mp hx).1
    exact ⟨hk,hx⟩
  · exact ⟨strip_index (col_sweeps F j) hx hi,
      hull_self hi ⟨j,hj,(hull_iff.mp hx).1⟩⟩

private theorem rect_on_col [DecidableEq V] {F : AlternatingFence D a c} {x : V} {j : Fin c}
    {o t h w : ℕ} (hx : x ∈ Rectangle F o t h w) (hj : x ∈ (F.cols.paths j).verts) :
    j.val ∈ Set.Ico t (t+w) ∧ x ∈ Strip (F.cols.paths j) F.rows o h := by
  rcases hx with ⟨i,hi,hx⟩ | ⟨k,hk,hx⟩
  · exact ⟨strip_index (row_sweeps F i) hx hj,
      hull_self hj ⟨i,hi,(hull_iff.mp hx).1⟩⟩
  · obtain rfl := unique_row F.cols hj (hull_iff.mp hx).1
    exact ⟨hk,hx⟩

private theorem rect_disjoint [DecidableEq V] (F : AlternatingFence D a c) {o o' h h' t t' w w'}
    (sep : t+w ≤ t') : Disjoint (Rectangle F o t h w) (Rectangle F o' t' h' w') := by
  apply Set.disjoint_left.mpr
  intro x a b
  rcases a with ⟨i,_,h⟩|⟨j,hj,h⟩
  · exact Set.disjoint_left.mp (disjoint_strips (row_sweeps F i) sep) h
      (rect_on_row b (hull_iff.mp h).1).2
  · exact hj.2.not_ge (sep.trans (rect_on_col b (hull_iff.mp h).1).1.1)

private theorem rect_mono (F : AlternatingFence D a c) {o t h w o' t' h' w' : ℕ}
    (rs : Set.Ico o (o+h) ⊆ Set.Ico o' (o'+h')) (cs : Set.Ico t (t+w) ⊆ Set.Ico t' (t'+w')) :
    Rectangle F o t h w ⊆ Rectangle F o' t' h' w' := by
  rintro x (⟨i,hi,hh⟩|⟨j,hj,hh⟩)
  · exact Or.inl ⟨i,rs hi,hull_mono (T := blockVertices F.cols t w) (T' := blockVertices F.cols t' w') (fun _ ⟨j,hj,h⟩ ↦ ⟨j,cs hj,h⟩) hh⟩
  · exact Or.inr ⟨j,cs hj,hull_mono (T := blockVertices F.rows o h) (T' := blockVertices F.rows o' h') (fun _ ⟨i,hi,h⟩ ↦ ⟨i,rs hi,h⟩) hh⟩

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

private def shift (o : ℕ) {m n : ℕ} (h : o+m ≤ n) : Fin m ↪o Fin n where
  toFun i := ⟨o+i.val,by omega⟩
  inj' := fun _ _ he ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  map_rel_iff' := by intro a b; change o+a.val ≤ o+b.val ↔ a.val ≤ b.val; omega

private theorem of_range {o m n : ℕ} (h : o+m ≤ n) {j : Fin n}
    (hj : j.val ∈ Set.Ico o (o+m)) : ∃ i : Fin m, shift o h i = j := by
  obtain ⟨hl,hr⟩ := hj
  exact ⟨⟨j.val-o,by omega⟩, Fin.ext (Nat.add_sub_of_le hl)⟩

private theorem first_of_arc [DecidableEq V] {P : DirPath D} {Z : Set V} (conv : ConvexOn P Z)
    {x y} (arc : P.toDirWalk.HasArc x y) (before : x ∉ Z) (after : y ∈ Z) :
    firstVertex P Z = y := by
  obtain ⟨hx,hy,hpos⟩ := arc_pos arc
  obtain ⟨hf,hz,le⟩ := first_spec (show Hits P Z from ⟨y,hy,after⟩)
  rcases lt_or_eq_of_le (le y hy after) with lt|eq
  · exact (before (conv hf hx hy (by omega) (by omega) hz after)).elim
  · exact pos_inj hf hy eq

private theorem entries [DecidableEq V] (F : AlternatingFence D a c) {o t h w}
    (hr : o+h ≤ a) (hc : t+w ≤ c) :
    ∃ E : Finset V, E.card ≤ h+w ∧ ∀ ⦃x y⦄, F.arcGraph.Adj x y →
      x ∉ Rectangle F o t h w → y ∈ Rectangle F o t h w → y ∈ E := by
  classical
  let R (i : Fin h) := firstVertex (F.rows.paths (shift o hr i))
    (Strip (F.rows.paths (shift o hr i)) F.cols t w)
  let C (j : Fin w) := firstVertex (F.cols.paths (shift t hc j))
    (Strip (F.cols.paths (shift t hc j)) F.rows o h)
  refine ⟨Finset.univ.image R ∪ Finset.univ.image C,
    (Finset.card_union_le ..).trans (Nat.add_le_add
      (by simpa using (Finset.card_image_le (s := Finset.univ) (f := R)))
      (by simpa using (Finset.card_image_le (s := Finset.univ) (f := C)))),?_⟩
  rintro x y (⟨i,arc⟩|⟨j,arc⟩) hx hy
  · obtain ⟨range,inside⟩ := rect_on_row hy (arc_pos arc).2.1
    obtain ⟨k,rfl⟩ := of_range hr range
    have eq := first_of_arc (hull_convex _ _) arc (fun hit ↦ hx (Or.inl ⟨_,range,hit⟩)) inside
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩)
  · obtain ⟨range,inside⟩ := rect_on_col hy (arc_pos arc).2.1
    obtain ⟨k,rfl⟩ := of_range hc range
    have eq := first_of_arc (hull_convex _ _) arc (fun hit ↦ hx (Or.inr ⟨_,range,hit⟩)) inside
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩)

private theorem miss_one {m : ℕ} (Z : Fin (m+1) → Set V) (dis : Pairwise fun i j ↦ Disjoint (Z i) (Z j))
    (f : Fin m → V) : ∃ i, ∀ j, f j ∉ Z i := by
  by_contra! all
  choose g hg using all
  have inj : Function.Injective g := by
    intro i j he
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (hg i) (he ▸ hg j)
  have := Fintype.card_le_of_injective _ inj
  simp at this

private theorem visiting_entry [Fintype V] [DecidableEq V] {F : AlternatingFence D a c}
    {b : V ⊕ V → ℤ} {U : Linkage D r} (ho : IsOrdering U F.arcGraph b) (i : Fin r)
    {Z : Set V} {z : ℤ} (constant : ∀ x ∈ Z, residualTime b x = z)
    (outside : firstVertex (U.paths i) {x | residualTime b x = z} ∉ Z)
    (hit : Hits (U.paths i) Z) :
    ∃ x y, x ∉ Z ∧ y ∈ Z ∧ F.arcGraph.Adj x y ∧ y ∈ (U.paths i).verts := by
  let P := U.paths i
  let y := firstVertex P Z
  obtain ⟨hy,yZ,first⟩ := first_spec hit
  have yval : residualTime b y = z := constant y yZ
  let v := firstVertex P {x | residualTime b x = z}
  obtain ⟨hv,vval,earlier⟩ := first_spec (show Hits P {x | residualTime b x = z} from ⟨y,hy,yval⟩)
  have lt : pos P v < pos P y := lt_of_le_of_ne (earlier _ hy yval)
    (fun eq ↦ outside ((pos_inj hv hy eq).symm ▸ yZ))
  let k := pos P y - 1
  have len : pos P y < P.verts.length := List.idxOf_lt_length_of_mem hy
  have next : k+1 = pos P y := by dsimp [k]; omega
  let x := P.verts.get ⟨k,by omega⟩
  have hx : x ∈ P.verts := List.get_mem ..
  have px : pos P x = k := pos_get ..
  have arc : P.toDirWalk.HasArc x y := by
    have h := at_arc P.toDirWalk k (by omega)
    have eqv : P.verts.get ⟨k+1,by omega⟩ = y :=
      (congrArg P.verts.get (Fin.ext (b := ⟨pos P y,len⟩) next)).trans (lookup (P := P) hy)
    exact eqv ▸ h
  have pre : x ∉ Z := fun h ↦ (show pos P x < pos P y by omega).not_ge (first _ hx h)
  have le := time_mono ho i hv hx (show pos P v ≤ pos P x by omega)
  have hinc := ho.2.1 x y ⟨i,arc⟩
  refine ⟨x,y,pre,yZ,?_,hy⟩
  by_contra off
  have incr := (hinc.2.2.2 off).trans_le hinc.2.2.1
  exact (le.trans_lt incr).ne (vval.trans yval.symm)

/-- Choose a box missing the first vertex of every constant-time stretch. A return
entering that box must then use a fence arc at its first entry. -/
private theorem equal_gap [Fintype V] [DecidableEq V] {F : AlternatingFence D (6*n) (3*n)}
    {U R₀ : Linkage D r} {R : Linkage D n} {b : V ⊕ V → ℤ} {k s N height width : ℕ}
    (hR : FullReturn F R) (sub : Subfamily R₀ R) (hm : LexMinimum F R₀ U)
    (ho : IsOrdering U F.arcGraph b) (S : Samples F b r N height width) (close : BoxClosure F k s)
    (amount : 4*s ≤ r) (heightRoom : 2*s+1 ≤ height) (widthRoom : (r+1)*s ≤ width)
    (i : Fin (2*N+3)) (eq : S.median i.castSucc = S.median i.succ) : EqualGap S R U k s i := by
  classical
  let top := S.row i + S.row i % 2
  have ht : S.row i ≤ top ∧ top ≤ S.row i+1 ∧ top%2=0 := by dsimp [top]; omega
  let start (j : Fin (r+1)) := S.col + j.val*s
  let box (j) := BoxIndex.mk top (start j)
  let Z (j) := CroppedBox F s top (start j)
  have cLim (j : Fin (r+1)) : start j+s ≤ S.col+width := by
    have h := (Nat.mul_le_mul_right s (show j.val+1 ≤ r+1 by omega)).trans widthRoom
    rw [Nat.add_mul,Nat.one_mul] at h
    dsimp [start]; omega
  have buf (j) : Buffered (box j) (6*n) (3*n) s := by
    have := S.above i; have := S.below i; have := (S.sample i.succ).isLt
    exact ⟨ht.2.2,by change 2*s+2 ≤ top; omega,by change top+2*s+(2*s+2) ≤ 6*n; omega,
      (cLim j).trans S.colsFit⟩
  have band (j) : Z j ⊆ Rectangle F (S.row i) S.col height width := by
    apply rect_mono F
    · exact Set.Ico_subset_Ico ht.1 (by omega)
    · exact Set.Ico_subset_Ico (Nat.le_add_right ..) (cLim j)
  have dis : Pairwise (fun i j ↦ Disjoint (Z i) (Z j)) := by
    have asc {i j : Fin (r+1)} (h : i<j) : Disjoint (Z i) (Z j) := by
      apply rect_disjoint F
      have le := Nat.mul_le_mul_right s (show i.val+1 ≤ j.val from h)
      rw [Nat.add_mul,Nat.one_mul] at le
      dsimp [start]; omega
    exact fun _ _ h ↦ (lt_or_gt_of_ne h).elim (fun lt ↦ asc lt) (fun gt ↦ (asc gt).symm)
  obtain ⟨j,miss⟩ := miss_one Z dis (fun l ↦ firstVertex (U.paths l)
    {x | residualTime b x = S.median i.castSucc})
  obtain ⟨E,sm,entry⟩ := entries F (o := top) (t := start j) (h := 2*s) (w := s)
    (by have h := (buf j).2.2.1; change top+2*s+(2*s+2) ≤ 6*n at h; omega) (cLim j |>.trans S.colsFit)
  let avoid (l : Fin r) := ∀ x ∈ (U.paths l).verts, x ∉ Z j
  have count : (Finset.univ.filter fun l ↦ ¬ avoid l).card ≤ 3*s := by
    apply (Finset.card_le_card (t := Finset.univ.filter fun l ↦ ¬ (U.paths l).toDirWalk.Avoids E) ?_).trans
      ((bad_paths U E).trans (by omega))
    intro l hl
    have h := (Finset.mem_filter.mp hl).2
    simp only [avoid,not_forall,not_not,exists_prop] at h
    have value (x) (h : x ∈ Z j) : residualTime b x = S.median i.castSucc := by
      have bnd := S.bounds i (band j h)
      exact le_antisymm bnd.2 (eq ▸ bnd.1)
    obtain ⟨x,y,hx,hy,arc,used⟩ := visiting_entry ho l value (miss l) h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun avoids ↦ avoids y used (entry arc hx hy)⟩
  have parts := (Finset.univ : Finset (Fin r)).card_filter_add_card_filter_not avoid
  simp only [Finset.card_univ,Fintype.card_fin] at parts
  have card : (Finset.univ.filter avoid).card = avoiders F U s (box j) := by
    unfold avoiders
    congr 1
    ext l
    simp [avoid,Z,box]
  rw [card] at parts
  have total : r ≤ avoiders F U s (box j)+3*s := parts.symm.trans_le (Nat.add_le_add_left count _)
  exact ⟨top,ht.1,by omega, Nat.add_le_add_left widthRoom _,buf,j,total,
    close_of_avoiders hR sub hm close (buf j)
      ((show ∀ a b c : ℕ, 4*a ≤ b → b ≤ c+3*a → a ≤ c by omega) _ _ _ amount total)⟩

private theorem sub_arc {P Q : DirPath D} (sub : Q.IsSubpath P) {x y}
    (arc : Q.toDirWalk.HasArc x y) : P.toDirWalk.HasArc x y := by
  let G : Digraph V := ⟨P.toDirWalk.HasArc⟩
  let A := Inside P (H := G) (fun h ↦ h)
  let B : DirWalk G := ⟨Q.verts,Q.nonempty,A.chain.infix sub⟩
  exact arc_adj (P := B) arc

private theorem sub_pos [DecidableEq V] {Q P : DirPath D} (sub : Q.IsSubpath P)
    {x y} (hx : x ∈ Q.verts) (hy : y ∈ Q.verts) : pos Q x ≤ pos Q y ↔ pos P x ≤ pos P y := by
  obtain ⟨o,h,_⟩ := infix_offset sub
  rw [h x hx,h y hy,Nat.add_le_add_iff_left]

private def ofPieces {l m : ℕ} (P : Linkage D m) (e : Fin l ↪ Fin m) (Q : Fin l → DirPath D)
    (sub : ∀ i, (Q i).IsSubpath (P.paths (e i))) : Linkage D l where
  paths := Q
  disjoint := fun i j h _ hx hy ↦ P.disjoint (e.injective.ne h) ((sub i).sublist.subset hx)
    ((sub j).sublist.subset hy)

private theorem stable_piece [DecidableEq V] {Q P : DirPath D} {p : V → Prop}
    (sub : Q.IsSubpath P) (st : Stable P p) : Stable Q p :=
  fun _ _ hx hy h ↦ st (sub.sublist.subset hx) (sub.sublist.subset hy) ((sub_pos sub hx hy).mp h)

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

private theorem clean_col_stable [Fintype V] [DecidableEq V] {F : AlternatingFence D a c}
    {U : Linkage D r} {b : V ⊕ V → ℤ} (o : IsOrdering U F.arcGraph b) {j : Fin c} {z : ℤ}
    (h : (F.cols.paths j).toDirWalk.Avoids (residualCut b z)) :
    Stable (F.cols.paths j) (fun x ↦ residualTime b x ≤ z) :=
  stable_of_avoids o _ (fun e ↦ Or.inr ⟨j,e⟩) h

section Bands

variable [Fintype V] {F : AlternatingFence D a c} {b : V ⊕ V → ℤ} {N height width : ℕ}
variable (S : Samples F b r N height width)

private abbrev middle (i : Fin N) := S.alternate i.succ.castSucc
private abbrev topGap := S.alternate 0
private abbrev bottomGap := S.alternate (Fin.last (N+1))
private abbrev highIdx := (S.alternate 1).castSucc
private abbrev lowIdx := (S.alternate (Fin.last N).castSucc).succ
private abbrev gapRect (i : Fin (2*N+3)) := Rectangle F (S.row i) S.col height width

private theorem separate (anti : StrictAnti S.median) {i j : Fin (N+2)} (h : i<j) :
    S.median (S.alternate j).castSucc < S.median (S.alternate i).succ := by
  apply anti
  change (S.alternate i).val+1 < (S.alternate j).val
  rw [S.alternateIndex,S.alternateIndex]
  change i.val < j.val at h
  omega

private theorem mid_in_band (i : Fin N) : gapRect S (middle S i) ⊆ middleBand S := by
  intro x hx
  have h := S.bounds _ hx
  refine ⟨(S.descending ?_).trans h.1, h.2.trans (S.descending ?_)⟩
  · change (S.alternate i.succ.castSucc).val+1 ≤ (S.alternate (Fin.last N).castSucc).val+1
    rw [S.alternateIndex,S.alternateIndex]
    change 2*(i.val+1)+1 ≤ 2*N+1
    omega
  · change (S.alternate 1).val ≤ (S.alternate i.succ.castSucc).val
    rw [S.alternateIndex,S.alternateIndex]
    change 2*1 ≤ 2*(i.val+1)
    omega

private theorem outer_values (anti : StrictAnti S.median) :
    (∀ x ∈ gapRect S (topGap S), S.median (highIdx S) < residualTime b x) ∧
    (∀ x ∈ gapRect S (bottomGap S), residualTime b x < S.median (lowIdx S)) := by
  constructor
  · exact fun _ hx ↦ (separate S anti (i := 0) (j := 1) (by change (0:ℕ)<1; decide)).trans_le (S.bounds _ hx).1
  · exact fun _ hx ↦ (S.bounds _ hx).2.trans_lt (separate S anti
      (i := (Fin.last N).castSucc) (j := Fin.last (N+1)) (by change N < N+1; omega))

private theorem make_middle [DecidableEq V] {U : Linkage D r} (ord : IsOrdering U F.arcGraph b)
    (anti : StrictAnti S.median) {h : ℕ} (room : h+2 ≤ width) (hh : 0<height) (hN : 0<N) :
    ∃ (A : Linkage D h) (T : Linkage D N), MiddlePaths S A T ∧
      (∀ j i, Meets (A.paths j) (T.paths i)) ∧
      (∀ j i l, i<l → PrecedesOn (A.paths j) (T.paths i) (T.paths l)) ∧
      ∀ i, ∀ x ∈ (T.paths i).verts, x ∈ gapRect S (middle S i) := by
  classical
  let col := (shift (S.col+1) (m := h) (n := c) (by have := S.colsFit; omega)).toEmbedding
  have crange (j) : (col j).val ∈ Set.Ico S.col (S.col+width) := by
    change S.col ≤ S.col+1+j.val ∧ S.col+1+j.val < S.col+width
    have := j.isLt; omega
  let row (i : Fin N) : Fin a := ⟨S.row (middle S i),by
    have := S.below (middle S i)
    have := (S.sample (middle S i).succ).isLt
    omega⟩
  have rrange (i) : (row i).val ∈ Set.Ico (S.row (middle S i)) (S.row (middle S i)+height) :=
    ⟨le_rfl,by change S.row _ < S.row _ + height; omega⟩
  let Z := middleBand S
  let H (i : Fin N) := Strip (F.rows.paths (row i)) F.cols S.col width
  have cell (i : Fin N) (j : Fin c) (cj : j.val ∈ Set.Ico S.col (S.col+width)) :
      ∀ x ∈ (F.contact (row i) j).verts, x ∈ H i ∧ x ∈ Z := by
    intro x hx
    have h : x ∈ H i := hull_self (on_row hx) ⟨j,cj,on_col hx⟩
    exact ⟨h,mid_in_band S i (Or.inl ⟨row i,rrange i,h⟩)⟩
  have colClip (j : Fin h) : ∃ Q, IsClip Q (F.cols.paths (col j)) Z := by
    let i : Fin N := ⟨0,hN⟩
    let x := (F.contact (row i) (col j)).start
    have hx := start_mem (F.contact (row i) (col j))
    have clean := S.colsClean (col j) (crange j)
    exact clip_exists ⟨x,on_col hx,(cell i (col j) (crange j) x hx).2⟩ (cut_convex
      (clean_col_stable ord (clean (lowIdx S)).2) (clean_col_stable ord (clean (highIdx S)).1))
  choose Ac hA using colClip
  let A := ofPieces F.cols col Ac (fun i ↦ (hA i).1)
  have rowClip (i : Fin N) : ∃ Q, IsClip Q (F.rows.paths (row i)) (H i) := by
    let j : Fin c := ⟨S.col, by have := S.colsFit; omega⟩
    have hj : j.val ∈ Set.Ico S.col (S.col+width) := ⟨le_rfl,by dsimp [j]; omega⟩
    have hx := start_mem (F.contact (row i) j)
    exact clip_exists ⟨_,on_row hx,(cell i j hj _ hx).1⟩ (hull_convex ..)
  choose Tc hT using rowClip
  have support (i) {x} (hx : x ∈ (Tc i).verts) : x ∈ gapRect S (middle S i) :=
    Or.inl ⟨row i,rrange i,((hT i).2 _ |>.mp hx).2⟩
  have timeSep {i l : Fin N} (h : i<l) {x y} (hx : x ∈ (Tc i).verts) (hy : y ∈ (Tc l).verts) :
      residualTime b y < residualTime b x :=
    ((S.bounds _ (support _ hy)).2.trans_lt (separate S anti
      (show i.succ.castSucc < l.succ.castSucc from Fin.succ_lt_succ_iff.mpr h))).trans_le
      (S.bounds _ (support _ hx)).1
  let T : Linkage D N := ⟨Tc, by
    intro i l ne x hx hy
    rcases lt_or_gt_of_ne ne with h|h
    · exact (timeSep h hx hy).false
    · exact (timeSep h hy hx).false⟩
  refine ⟨A,T,⟨⟨col,fun j ↦ ⟨?_,?_,hA j⟩⟩,row,fun i ↦ ⟨rrange i,hT i⟩⟩,?_,?_,fun i _ hx ↦ support i hx⟩
  · change S.col < S.col+1+j.val; omega
  · change S.col+1+j.val+1 < S.col+width; have := j.isLt; omega
  · intro j i
    have hx := start_mem (F.contact (row i) (col j))
    have hc := cell i (col j) (crange j) _ hx
    exact ⟨_,((hA j).2 _).mpr ⟨on_col hx,hc.2⟩,((hT i).2 _).mpr ⟨on_row hx,hc.1⟩⟩
  · intro j i l hil
    apply precedes
    intro x y hx hxi hy hyl
    by_contra! rev
    let z := S.median (middle S l).castSucc
    have stable := stable_piece (hA j).1 (clean_col_stable ord
      (S.colsClean _ (crange j) (middle S l).castSucc).1)
    have le := stable hy hx rev (S.bounds _ (support l hyl)).2
    exact (separate S anti (show i.succ.castSucc < l.succ.castSucc from Fin.succ_lt_succ_iff.mpr hil)).not_ge
      ((S.bounds _ (support i hxi)).1.trans le)

end Bands

section OuterBoxes
variable [Fintype V] {F : AlternatingFence D a c} {b : V ⊕ V → ℤ} {N height width : ℕ}
variable (S : Samples F b r N height width)

private theorem boxes_exist (s : ℕ) (hN : 0<N) (budget : s ≤ r)
    (ht : (s+1)*(2*s+8) ≤ height) (wd : s ≤ width) : Nonempty (Boxes S s) := by
  let base (i : Fin (2*N+3)) := S.row i + S.row i % 2
  have even (i) : base i % 2 = 0 := by dsimp [base]; omega
  have room (i) : S.row i ≤ base i ∧ base i ≤ S.row i+1 := by dsimp [base]; omega
  let B (i : Fin (2*N+3)) (j : Fin s) := BoxIndex.mk (base i+4+j.val*(2*s+6)) S.col
  have fits (i j) : S.row i+3 ≤ (B i j).row ∧ (B i j).row+2*s+3 ≤ S.row i+height := by
    have le := Nat.mul_le_mul_right (2*s+6) (show j.val+1 ≤ s from j.isLt)
    have more := Nat.mul_le_mul_left s (show 2*s+6 ≤ 2*s+8 by omega)
    rw [Nat.add_mul,Nat.one_mul] at le ht
    dsimp [B]
    have := room i
    omega
  let mi : Fin N := ⟨0,hN⟩
  let m := middle S mi
  let box := BoxIndex.mk (base m) S.col
  have space : 2*s+1 ≤ height := by
    have ht' := ht
    rw [Nat.add_mul,Nat.one_mul] at ht'
    omega
  have midFit : S.row m ≤ box.row ∧ box.row+2*s ≤ S.row m+height :=
    ⟨(room m).1,by change base m+2*s ≤ _; have := room m; omega⟩
  have buffer (i) (z : BoxIndex) (par : z.row%2=0) (h₁ : S.row i ≤ z.row)
      (h₂ : z.row+2*s ≤ S.row i+height) (hz : z.col=S.col) :
      Buffered z a c s ∧ S.col ≤ z.col ∧ z.col+s ≤ S.col+width := by
    have := S.above i; have := S.below i; have := (S.sample i.succ).isLt; have := S.colsFit
    exact ⟨⟨par,by omega,by omega,by omega⟩,by omega,by omega⟩
  have bf (i j) := buffer i (B i j) (by
    change (base i+4+j.val*(2*s+6))%2=0
    simp [Nat.add_mod,Nat.mul_mod,even]) (by have := (fits i j).1; omega)
    (by have := (fits i j).2; omega) rfl
  have apart (q) {i j : Fin s} (h : i<j) : (B q i).row+2*s+6 ≤ (B q j).row := by
    have le := Nat.mul_le_mul_right (2*s+6) (show i.val+1 ≤ j.val from h)
    rw [Nat.add_mul,Nat.one_mul] at le
    dsimp [B]; omega
  refine ⟨⟨B (topGap S), B (bottomGap S),box,mi,fits _,fits _,midFit,
    fun i j h ↦ ⟨apart _ h,apart _ h⟩,?_⟩⟩
  rintro z (⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl)
  · exact bf _ _
  · exact bf _ _
  · exact buffer m box (even m) midFit.1 midFit.2 rfl

private theorem missing_boxes [DecidableEq V] {s : ℕ} (B : Boxes S s) (U : Linkage D r)
    (small : ∀ box, B.Chosen box → avoiders F U s box < s) :
    let visits := fun i : Fin r ↦ ∀ box, B.Chosen box → Hits (U.paths i) (CroppedBox F s box.row box.col)
    (Finset.univ.filter fun i ↦ ¬ visits i).card ≤ (2*s+1)*(s-1) := by
  classical
  let K := (Finset.univ.image B.upper ∪ Finset.univ.image B.lower) ∪ {B.middle}
  have chosen (z) : z ∈ K ↔ B.Chosen z := by
    simp only [K,Boxes.Chosen,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    grind
  have card : K.card ≤ 2*s+1 := by
    calc
      _ ≤ _ := Finset.card_union_le ..
      _ ≤ s+s+1 := Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add
        (by simpa using (Finset.card_image_le (s := Finset.univ) (f := B.upper)))
        (by simpa using (Finset.card_image_le (s := Finset.univ) (f := B.lower))))) (by simp)
      _ = _ := by omega
  let avoid (z : BoxIndex) := Finset.univ.filter fun i ↦
    ∀ x ∈ (U.paths i).verts, x ∉ CroppedBox F s z.row z.col
  have bound (z) (hz : z ∈ K) : (avoid z).card ≤ s-1 := by
    have eq : (avoid z).card = avoiders F U s z := by unfold avoiders avoid; congr 1; ext; simp
    rw [eq]
    have := small z ((chosen z).mp hz)
    omega
  apply (Finset.card_le_card (t := K.biUnion avoid) ?_).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ bound).trans (Nat.mul_le_mul_right _ card))
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  simp only [not_forall, exists_prop] at h
  obtain ⟨z,hz,absent⟩ := h
  exact Finset.mem_biUnion.mpr ⟨z,(chosen z).mpr hz,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x hx h ↦ absent ⟨x,hx,h⟩⟩⟩

private theorem take_labels {m l : ℕ} (A : Finset (Fin m)) (h : l ≤ A.card) :
    ∃ e : Fin l ↪o Fin m, ∀ j, e j ∈ A := by
  obtain ⟨B,hB,eq⟩ := Finset.exists_subset_card_eq h
  exact ⟨B.orderEmbOfFin eq,fun j ↦ hB (B.orderEmbOfFin_mem eq j)⟩

end OuterBoxes

private theorem along {m : ℕ} {A : Set V} (f : Fin m → V) {a b : Fin m} (hab : a ≤ b)
    (step : ∀ i j : Fin m, a ≤ i → j ≤ b → i.val + 1 = j.val → Route D A (f i) (f j)) :
    Route D A (f a) (f b) := by
  obtain ⟨b,hb⟩ := b
  induction b with
  | zero =>
    have he : a = ⟨0,hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab)
    subst a
    exact .refl
  | succ b ih =>
    rcases lt_or_eq_of_le hab with h | h
    · let k : Fin m := ⟨b, by omega⟩
      have hak : a ≤ k := Nat.le_of_lt_succ h
      have hkb : k ≤ (⟨b+1,hb⟩ : Fin m) := Nat.le_succ _
      exact (ih k.isLt hak (fun i j hai hj he ↦ step i j hai (hj.trans hkb) he)).trans
        (step k _ hak le_rfl rfl)
    · rw [h]

private theorem walkInterval {B : Digraph V} {A : Set V} (P : DirWalk D)
    {i j : Fin P.verts.length} (hij : i ≤ j)
    (edge : ∀ k l : Fin P.verts.length, i ≤ k → l ≤ j → k.val+1=l.val →
      B.Adj (P.verts.get k) (P.verts.get l) ∧ P.verts.get l ∈ A) :
    Route B A (P.verts.get i) (P.verts.get j) :=
  along _ hij fun k l hk hl he ↦ .single (edge k l hk hl he)

private theorem pathInterval [DecidableEq V] {B : Digraph V} {A : Set V} (P : DirPath D)
    {x y : V} (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hxy : pos P x ≤ pos P y)
    (edge : ∀ u v, P.toDirWalk.HasArc u v → u ∈ P.verts → v ∈ P.verts →
      pos P x ≤ pos P u → pos P u + 1 = pos P v → pos P v ≤ pos P y → B.Adj u v ∧ v ∈ A) :
    Route B A x y := by
  rw [← lookup hx, ← lookup hy]
  apply walkInterval P.toDirWalk hxy
  rintro ⟨k,hk⟩ ⟨l,hl⟩ hki hlj he
  change k+1=l at he
  subst l
  apply edge _ _ (at_arc _ _ hl) (List.get_mem ..) (List.get_mem ..)
  · rw [show pos P P.verts[k] = k from pos_get P ⟨k,hk⟩]; exact hki
  · rw [show pos P P.verts[k] = k from pos_get P ⟨k,hk⟩, show pos P P.verts[k+1] = k+1 from pos_get P ⟨_,hl⟩]
  · rw [show pos P P.verts[k+1] = k+1 from pos_get P ⟨_,hl⟩]; exact hlj

private theorem segment [DecidableEq V] {G : Digraph V} {T : Set V}
    (P : DirPath D) (arc : ∀ {u v}, P.toDirWalk.HasArc u v → G.Adj u v)
    {x y} (hx : x ∈ P.verts) (hy : y ∈ P.verts) (le : pos P x ≤ pos P y)
    (ok : ∀ v ∈ P.verts, pos P x ≤ pos P v → pos P v ≤ pos P y → v ∈ T) : Route G T x y :=
  pathInterval P hx hy le (fun _ v e _ hv h₁ hs h₂ ↦ ⟨arc e,ok v hv (by omega) h₂⟩)

private theorem hull_segment [DecidableEq V] {G : Digraph V} {S T : Set V} {P : DirPath D}
    (arc : ∀ {u v}, P.toDirWalk.HasArc u v → G.Adj u v)
    (sub : contactHull P S ⊆ T) {x y} (hx : x ∈ contactHull P S) (hy : y ∈ contactHull P S)
    (le : pos P x ≤ pos P y) : Route G T x y :=
  segment P arc (hull_iff.mp hx).1 (hull_iff.mp hy).1 le (fun _ hv h₁ h₂ ↦ sub
    (hull_convex P S (hull_iff.mp hx).1 hv (hull_iff.mp hy).1 h₁ h₂ hx hy))

private abbrev AtContact (F : AlternatingFence D a c) (o t h w : ℕ) (x : V) :=
  ∃ (i : Fin a) (j : Fin c), i.val ∈ Set.Ico o (o+h) ∧ j.val ∈ Set.Ico t (t+w) ∧
    x ∈ (F.contact i j).verts

private theorem contact_in_rect [DecidableEq V] {F : AlternatingFence D a c} {o t h w} {i j x}
    (hi : (i : Fin a).val ∈ Set.Ico o (o+h)) (hj : (j : Fin c).val ∈ Set.Ico t (t+w))
    (hx : x ∈ (F.contact i j).verts) : x ∈ Rectangle F o t h w :=
  Or.inl ⟨i,hi,hull_self (on_row hx) ⟨j,hj,on_col hx⟩⟩

private theorem ports [DecidableEq V] {F : AlternatingFence D a c} {o t h w} {x : V}
    (hx : x ∈ Rectangle F o t h w) :
    (∃ y, AtContact F o t h w y ∧ Route F.arcGraph (Rectangle F o t h w) y x) ∧
    (∃ y, AtContact F o t h w y ∧ Route F.arcGraph (Rectangle F o t h w) x y) := by
  rcases hx with ⟨i,hi,hh⟩|⟨j,hj,hh⟩
  · obtain ⟨_,⟨l,hl,⟨j,hj,hjl⟩,le⟩,v,hv,⟨k,hk,hkv⟩,ge⟩ := hull_iff.mp hh
    have seg := @hull_segment _ D _ F.arcGraph (blockVertices F.cols t w) (Rectangle F o t h w)
      (F.rows.paths i) (fun {_ _} e ↦ Or.inl ⟨i,e⟩) (fun _ m ↦ Or.inl ⟨i,hi,m⟩)
    exact ⟨⟨l,⟨i,j,hi,hj,F.allCommon i j l hl hjl⟩,seg (hull_self hl ⟨j,hj,hjl⟩) hh le⟩,
      ⟨v,⟨i,k,hi,hk,F.allCommon i k v hv hkv⟩,seg hh (hull_self hv ⟨k,hk,hkv⟩) ge⟩⟩
  · obtain ⟨_,⟨l,hl,⟨i,hi,hil⟩,le⟩,v,hv,⟨k,hk,hkv⟩,ge⟩ := hull_iff.mp hh
    have seg := @hull_segment _ D _ F.arcGraph (blockVertices F.rows o h) (Rectangle F o t h w)
      (F.cols.paths j) (fun {_ _} e ↦ Or.inr ⟨j,e⟩) (fun _ m ↦ Or.inr ⟨j,hj,m⟩)
    exact ⟨⟨l,⟨i,j,hi,hj,F.allCommon i j l hil hl⟩,seg (hull_self hl ⟨i,hi,hil⟩) hh le⟩,
      ⟨v,⟨k,j,hk,hj,F.allCommon k j v hkv hv⟩,seg hh (hull_self hv ⟨k,hk,hkv⟩) ge⟩⟩

private theorem row_turn [DecidableEq V] {F : AlternatingFence D a c} {o t h w} {i : Fin a} {j k : Fin c}
    (hi : i.val ∈ Set.Ico o (o+h)) (hj : j.val ∈ Set.Ico t (t+w)) (hk : k.val ∈ Set.Ico t (t+w))
    (par : i.val%2 = if j ≤ k then 0 else 1) : Route F.arcGraph (Rectangle F o t h w)
      (F.contact i j).start (F.contact i k).start := by
  have hy := start_mem (F.contact i j)
  have hz := start_mem (F.contact i k)
  apply hull_segment (P := F.rows.paths i) (S := blockVertices F.cols t w)
    (fun e ↦ Or.inl ⟨i,e⟩) (fun _ m ↦ Or.inl ⟨i,hi,m⟩)
    (hull_self (on_row hy) ⟨j,hj,on_col hy⟩) (hull_self (on_row hz) ⟨k,hk,on_col hz⟩)
  rcases lt_trichotomy j k with lt|rfl|gt
  · rw [ite_eq_left lt.le] at par
    exact (ordered_pos (by simpa [par] using F.rowOrder i j k lt) (on_row hy) (on_row hz) hy hz).le
  · rfl
  · rw [ite_eq_right gt.not_ge] at par
    exact (ordered_pos (by simpa [show i.val%2 ≠ 0 by omega] using F.rowOrder i k j gt)
      (on_row hy) (on_row hz) hy hz).le

private theorem col_segment [DecidableEq V] {F : AlternatingFence D a c} {o t h w} {i k : Fin a} {j : Fin c}
    (hi : i.val ∈ Set.Ico o (o+h)) (hk : k.val ∈ Set.Ico o (o+h)) (hj : j.val ∈ Set.Ico t (t+w))
    (lt : i<k) {x y} (hx : x ∈ (F.contact i j).verts) (hy : y ∈ (F.contact k j).verts) :
    Route F.arcGraph (Rectangle F o t h w) x y :=
  hull_segment (P := F.cols.paths j) (S := blockVertices F.rows o h) (fun e ↦ Or.inr ⟨j,e⟩)
    (fun _ m ↦ Or.inr ⟨j,hj,m⟩) (hull_self (on_col hx) ⟨i,hi,on_row hx⟩)
    (hull_self (on_col hy) ⟨k,hk,on_row hy⟩)
    (ordered_pos (F.colOrder j i k lt) (on_col hx) (on_col hy) hx hy).le

private abbrev zone (F : AlternatingFence D a c) (box : BoxIndex) (s t w : ℕ) :=
  Rectangle F (box.row-2) t (2*s+4) w

private theorem parity_row {a v : ℕ} (bound : v+1 < a) (p : ℕ) (hp : p < 2) :
    ∃ i : Fin a, v ≤ i.val ∧ i.val ≤ v+1 ∧ i.val%2=p := by
  by_cases h : v%2=p
  · exact ⟨⟨v,by omega⟩,le_rfl,Nat.le_succ _,h⟩
  · exact ⟨⟨v+1,bound⟩,Nat.le_succ _,le_rfl,by dsimp; omega⟩

/-- Reach a box vertex from the specified column by turning above the box. A turn
below the box gives the outgoing route back to that column. -/
private theorem zone_bridges [DecidableEq V] (F : AlternatingFence D a c) {box : BoxIndex}
    {s t w : ℕ} (above : 2 ≤ box.row) (below : box.row+2*s+2 ≤ a)
    (left : t ≤ box.col) (right : box.col+s ≤ t+w) (q : Fin c) (hq : q.val ∈ Set.Ico t (t+w))
    {x : V} (hx : x ∈ CroppedBox F s box.row box.col) :
    (∃ y ∈ (F.cols.paths q).verts, y ∈ zone F box s t w ∧ Route F.arcGraph (zone F box s t w) y x) ∧
    (∃ y ∈ (F.cols.paths q).verts, y ∈ zone F box s t w ∧ Route F.arcGraph (zone F box s t w) x y) := by
  have rsub : Set.Ico box.row (box.row+2*s) ⊆ Set.Ico (box.row-2) (box.row-2+(2*s+4)) :=
    Set.Ico_subset_Ico (by omega) (by omega)
  have csub := Set.Ico_subset_Ico left right
  have sub := rect_mono F rsub csub
  obtain ⟨⟨u,⟨i,j,hi,hj,hu⟩,ru⟩,v,⟨i',j',hi',hj',hv⟩,rv⟩ := ports (F := F) (o := box.row)
    (t := box.col) (h := 2*s) (w := s) hx
  constructor
  · obtain ⟨k,h₀,h₁,par⟩ := parity_row (a := a) (v := box.row-2) (by omega)
      (if q ≤ j then 0 else 1) (by split <;> decide)
    have hk : k.val ∈ Set.Ico (box.row-2) (box.row-2+(2*s+4)) := ⟨h₀,by omega⟩
    have hit := start_mem (F.contact k q)
    exact ⟨_,on_col hit,contact_in_rect hk hq hit,(row_turn hk hq (csub hj) par).trans
      ((col_segment hk (rsub hi) (csub hj) (show k.val < i.val by have := hi.1; omega)
        (start_mem _) hu).trans (ru.mono sub))⟩
  · obtain ⟨k,h₀,h₁,par⟩ := parity_row (a := a) (v := box.row+2*s) (by omega)
      (if j' ≤ q then 0 else 1) (by split <;> decide)
    have hk : k.val ∈ Set.Ico (box.row-2) (box.row-2+(2*s+4)) := ⟨by omega,by omega⟩
    have hit := start_mem (F.contact k q)
    exact ⟨_,on_col hit,contact_in_rect hk hq hit,(rv.mono sub).trans
      ((col_segment (rsub hi') hk (csub hj') (show i'.val < k.val by have := hi'.2; omega)
        hv (start_mem _)).trans (row_turn hk (csub hj') hq par))⟩

private theorem zones_separate [DecidableEq V] (F : AlternatingFence D a c) {p q : BoxIndex} {s t w}
    (sep : p.row+2*s+6 ≤ q.row) : Disjoint (zone F p s t w) (zone F q s t w) := by
  have le : p.row-2+(2*s+4) ≤ q.row-2 := by omega
  apply Set.disjoint_left.mpr
  intro x hp hq
  rcases hp with ⟨i,hi,hr⟩|⟨j,_,hc⟩
  · exact hi.2.not_ge (le.trans (rect_on_row hq (hull_iff.mp hr).1).1.1)
  · exact Set.disjoint_left.mp (disjoint_strips (col_sweeps F j) le) hc
      (rect_on_col hq (hull_iff.mp hc).1).2

private theorem inner_ne [DecidableEq V] (P : DirPath D) {x} (hx : x ∈ P.verts.tail.dropLast) :
    x ≠ P.start ∧ x ≠ P.finish := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_dropLast,List.length_tail] at hi
  simp only [List.getElem_dropLast,List.getElem_tail] at eq
  have px : pos P x = i+1 := eq ▸ (pos_get P ⟨_,by omega⟩)
  exact ⟨fun e ↦ by rw [e,start_pos] at px; omega,
    fun e ↦ by rw [e,finish_pos] at px; omega⟩

private theorem walk_from_route [DecidableEq V] {G : Digraph V} {Z T : Set V} {x y : V}
    (hx : x ∈ T) (p : Route G {v | v ∈ T ∧ (v ∉ Z ∨ v=x ∨ v=y)} x y) :
    ∃ w : DirWalk G, (w.start=x ∧ w.finish=y ∧ ∀ v ∈ w.verts.tail.dropLast, v ∉ Z) ∧
      ∀ v ∈ w.verts, v ∈ T := by
  let A := {v | v ∈ T ∧ (v ∉ Z ∨ v=x ∨ v=y)}
  let H : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ v ∈ A⟩
  obtain ⟨l,hn,hc,hs,he⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen p
  obtain ⟨P,ps,pe,_⟩ := walkAvoiding_simple (D := H) (X := ∅)
    ⟨⟨l,hn,hc⟩,hs,he,by simp [DirWalk.Avoids]⟩
  have mem := P.chain.induction (· ∈ A) _ (fun {_ _} h _ ↦ h.2)
    (fun _ ↦ (show P.start ∈ A from ps ▸ ⟨hx,Or.inr (Or.inl rfl)⟩))
  let Q := liftPath P (show H ≤ G from fun _ _ e ↦ e.1)
  refine ⟨Q.toDirWalk,⟨ps,pe,?_⟩,fun v hv ↦ (mem v hv).1⟩
  intro v hv
  have ne := inner_ne P hv
  obtain hn|eq|eq := (mem v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))).2
  · exact hn
  · exact (ne.1 (eq.trans ps.symm)).elim
  · exact (ne.2 (eq.trans pe.symm)).elim

private theorem join_clips [DecidableEq V] {G : Digraph V} {Z T : Set V} {I J P Q : DirPath D}
    (hI : IsClip I P Z) (hJ : IsClip J Q Z) {v w}
    (pv : v ∈ P.verts) (after : pos P I.finish ≤ pos P v)
    (qw : w ∈ Q.verts) (before : pos Q w ≤ pos Q J.start)
    (arcP : ∀ {x y}, P.toDirWalk.HasArc x y → G.Adj x y)
    (arcQ : ∀ {x y}, Q.toDirWalk.HasArc x y → G.Adj x y)
    (outside : ∀ x ∈ T, x ∉ Z) (through : Route G T v w) :
    ∃ W : DirWalk G, (W.start=I.finish ∧ W.finish=J.start ∧
      ∀ x ∈ W.verts.tail.dropLast, x ∉ Z) ∧ ∀ x ∈ W.verts, x ∈ P.verts ∨ x ∈ T ∨ x ∈ Q.verts := by
  let S := {x | x ∈ P.verts ∨ x ∈ T ∨ x ∈ Q.verts}
  let A := {x | x ∈ S ∧ (x ∉ Z ∨ x=I.finish ∨ x=J.start)}
  have hi := hI.1.sublist.subset (finish_mem I)
  have hj := hJ.1.sublist.subset (start_mem J)
  have p₁ : Route G A I.finish v := by
    apply segment P arcP hi pv after
    intro x hx late _
    refine ⟨Or.inl hx,?_⟩
    by_cases h : x ∈ Z
    · have ub := (on_bounds hI.1 ((hI.2 x).mpr ⟨hx,h⟩)).2
      exact Or.inr (Or.inl (pos_inj hx hi (le_antisymm ub late)))
    · exact Or.inl h
  have p₂ : Route G A w J.start := by
    apply segment Q arcQ qw hj before
    intro x hx _ early
    refine ⟨Or.inr (Or.inr hx),?_⟩
    by_cases h : x ∈ Z
    · have lb := (on_bounds hJ.1 ((hJ.2 x).mpr ⟨hx,h⟩)).1
      exact Or.inr (Or.inr (pos_inj hx hj (le_antisymm early lb)))
    · exact Or.inl h
  exact walk_from_route (T := S) (Or.inl hi) (p₁.trans ((through.mono
    (fun x hx ↦ (show x ∈ A from ⟨Or.inr (Or.inl hx),Or.inl (outside x hx)⟩))).trans p₂))

private theorem pack_three [DecidableEq V] {G : Digraph V} {l s m : ℕ}
    (P : Linkage D l) (Q : Linkage D m) (T : Fin s → Set V)
    (e : Fin s ↪ Fin l) (f : Fin s ↪ Fin m) (W : Fin s → DirWalk G)
    (dis : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (sub : ∀ i x, x ∈ (W i).verts → x ∈ (P.paths (e i)).verts ∨ x ∈ T i ∨ x ∈ (Q.paths (f i)).verts) :
    CongestionAtMost W 3 := by
  classical
  intro x
  let A := Finset.univ.filter (fun i ↦ x ∈ (P.paths (e i)).verts)
  let B := Finset.univ.filter (fun i ↦ x ∈ T i)
  let C := Finset.univ.filter (fun i ↦ x ∈ (Q.paths (f i)).verts)
  have oneA : A.card ≤ 1 := Finset.card_le_one_iff.mpr fun {_ _} hi hj ↦
    e.injective (unique_row P (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have oneB : B.card ≤ 1 := Finset.card_le_one_iff.mpr fun {_ _} hi hj ↦
    Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (dis ne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have oneC : C.card ≤ 1 := Finset.card_le_one_iff.mpr fun {_ _} hi hj ↦
    f.injective (unique_row Q (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  apply (Finset.card_le_card (t := A ∪ (B ∪ C)) ?_).trans
    ((Finset.card_union_le ..).trans (by have h := Finset.card_union_le B C; omega))
  intro i hi
  rcases sub i x (Finset.mem_filter.mp hi).2 with h|h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

private theorem route_graph_mono {G H : Digraph V} (le : G ≤ H) {T : Set V} {x y} (p : Route G T x y) :
    Route H T x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨le e.1,e.2⟩

section Pairings
variable [Fintype V] [DecidableEq V] {F : AlternatingFence D a c} {b : V ⊕ V → ℤ}
variable {N height width s h g : ℕ} {S : Samples F b r N height width}

private abbrev Visits (B : Boxes S s) (U : Linkage D r) (i : Fin r) :=
  ∀ z, B.Chosen z → Hits (U.paths i) (CroppedBox F s z.row z.col)

omit [DecidableEq V] in
private theorem box_sub {B : Boxes S s} {z : BoxIndex} (pick : B.Chosen z)
    {i : Fin (2*N+3)} (above : S.row i ≤ z.row) (below : z.row+2*s ≤ S.row i+height) :
    CroppedBox F s z.row z.col ⊆ gapRect S i :=
  rect_mono F (Set.Ico_subset_Ico above below) (Set.Ico_subset_Ico
    (B.fits z pick).2.1 (B.fits z pick).2.2)

private theorem collect_returns {U : Linkage D r} (ord : IsOrdering U F.arcGraph b)
    (anti : StrictAnti S.median) (boxes : Boxes S s) {T : Linkage D N}
    (hT : ∀ i x, x ∈ (T.paths i).verts → x ∈ gapRect S (middle S i))
    (lim : g+(2*s+1)*(s-1) ≤ r) (bad : (Finset.univ.filter fun i ↦ ¬ Visits boxes U i).card ≤ (2*s+1)*(s-1)) :
    ∃ (pick : Fin g ↪ Fin r) (B : Linkage D g),
      (∀ i, Visits boxes U (pick i) ∧ IsClip (B.paths i) (U.paths (pick i)) (middleBand S)) ∧
      (∀ j i l, i<l → PrecedesOn (B.paths j) (T.paths l) (T.paths i)) := by
  classical
  let good := Visits boxes U
  have parts := (Finset.univ : Finset (Fin r)).card_filter_add_card_filter_not good
  simp only [Finset.card_univ,Fintype.card_fin] at parts
  have nGood : g ≤ (Finset.univ.filter good).card :=
    (show ∀ c d m, g+m ≤ r → d ≤ m → c+d=r → g≤c by omega) _ _ _ lim bad parts
  obtain ⟨pick,hpick⟩ := take_labels _ nGood
  have visits (i) : Visits boxes U (pick i) := (Finset.mem_filter.mp (hpick i)).2
  have gets (j) : ∃ Q, IsClip Q (U.paths (pick j)) (middleBand S) := by
    have ch : boxes.Chosen boxes.middle := Or.inr (Or.inr rfl)
    obtain ⟨x,hx,hb⟩ := visits j _ ch
    exact clip_exists ⟨x,hx,mid_in_band S boxes.middleGap (box_sub ch boxes.middleFits.1 boxes.middleFits.2 hb)⟩
      (mono_convex (fun _ _ h₁ h₂ le ↦ time_mono ord (pick j) h₁ h₂ le) _ _)
  choose B hb using gets
  refine ⟨pick.toEmbedding, ofPieces U pick.toEmbedding B (fun j ↦ (hb j).1),
    fun i ↦ ⟨visits i,hb i⟩,?_⟩
  intro j i l hil
  apply precedes
  intro x y hx hxl hy hyi
  by_contra! rev
  have h := time_mono ord (pick j) ((hb j).1.sublist.subset hy) ((hb j).1.sublist.subset hx)
    ((sub_pos (hb j).1 hy hx).mp rev)
  exact (separate S anti (show i.succ.castSucc < l.succ.castSucc from Fin.succ_lt_succ_iff.mpr hil)).not_ge
    (((S.bounds _ (hT i y hyi)).1.trans h).trans (S.bounds _ (hT l x hxl)).2)

private theorem layer_data (boxes : Boxes S s) (box : Fin s → BoxIndex) (i : Fin (2*N+3))
    (chosen : ∀ j, boxes.Chosen (box j)) (fits : ∀ j, S.row i+3 ≤ (box j).row ∧
      (box j).row+2*s+3 ≤ S.row i+height)
    (sep : ∀ j k, j<k → (box j).row+2*s+6 ≤ (box k).row) :
    (∀ j, zone F (box j) s S.col width ⊆ gapRect S i) ∧
    (∀ j, CroppedBox F s (box j).row (box j).col ⊆ zone F (box j) s S.col width) ∧
    Pairwise (fun j k ↦ Disjoint (zone F (box j) s S.col width) (zone F (box k) s S.col width)) := by
  refine ⟨?_,?_,fun j k ne ↦ (lt_or_gt_of_ne ne).elim
    (fun h ↦ zones_separate F (sep _ _ h)) (fun h ↦ (zones_separate F (sep _ _ h)).symm)⟩
  · intro j
    obtain ⟨above,below⟩ := fits j
    exact rect_mono F (Set.Ico_subset_Ico (by omega) (by omega)) (fun _ h ↦ h)
  · intro j
    obtain ⟨above,below⟩ := fits j
    exact rect_mono F (Set.Ico_subset_Ico (by omega) (by omega)) (Set.Ico_subset_Ico
      (boxes.fits _ (chosen j)).2.1 (boxes.fits _ (chosen j)).2.2)

/-- Assign each prescribed pair its own outer box. The column extensions, box
regions and return extensions each account for at most one walk through a vertex. -/
private theorem outer_pairs {A : Linkage D h} {B : Linkage D g} {U : Linkage D r}
    (ord : IsOrdering U F.arcGraph b) (anti : StrictAnti S.median) (boxes : Boxes S s)
    (col : Fin h ↪ Fin c) (colData : ∀ i, S.col < (col i).val ∧ (col i).val+1 < S.col+width ∧
      IsClip (A.paths i) (F.cols.paths (col i)) (middleBand S))
    (ret : Fin g ↪ Fin r) (retData : ∀ i, Visits boxes U (ret i) ∧
      IsClip (B.paths i) (U.paths (ret i)) (middleBand S)) :
    PairsOutside (F.arcGraph ⊔ U.arcGraph) (middleBand S) s A B ∧
    PairsOutside (F.arcGraph ⊔ U.arcGraph) (middleBand S) s B A := by
  classical
  let G := F.arcGraph ⊔ U.arcGraph
  have cfit (j) : (col j).val ∈ Set.Ico S.col (S.col+width) :=
    ⟨(colData j).1.le,(Nat.lt_succ_self _).trans (colData j).2.1⟩
  have ca (j) {x y} (a : (F.cols.paths (col j)).toDirWalk.HasArc x y) : G.Adj x y :=
    Or.inl (Or.inr ⟨_,a⟩)
  have ua (j) {x y} (a : (U.paths (ret j)).toDirWalk.HasArc x y) : G.Adj x y := Or.inr ⟨_,a⟩
  obtain ⟨up,down⟩ := outer_values S anti
  constructor
  · intro f t
    let box := boxes.lower
    let layer j := zone F (box j) s S.col width
    have chosen (j) : boxes.Chosen (box j) := Or.inr (Or.inl ⟨j,rfl⟩)
    obtain ⟨layerSub,boxSub,dis⟩ := layer_data boxes box _ chosen boxes.lowerFits
      (fun _ _ h ↦ (boxes.separated _ _ h).2)
    have below (j) {x} (hx : x ∈ layer j) := down x (layerSub j hx)
    have build (j : Fin s) : ∃ W : DirWalk G,
        (W.start=(A.paths (f j)).finish ∧ W.finish=(B.paths (t j)).start ∧
          ∀ x ∈ W.verts.tail.dropLast, x ∉ middleBand S) ∧ ∀ x ∈ W.verts,
          x ∈ (F.cols.paths (col (f j))).verts ∨ x ∈ layer j ∨ x ∈ (U.paths (ret (t j))).verts := by
      obtain ⟨x,hx,hz⟩ := (retData (t j)).1 _ (chosen j)
      obtain ⟨bf,lc,rc⟩ := boxes.fits _ (chosen j)
      have room := boxes.lowerFits j
      obtain ⟨⟨y,hy,ly,path⟩,_⟩ := zone_bridges F (box := box j) (s := s) (by dsimp [box]; have := room.1; omega)
        (by have h := bf.2.2.1; omega) lc rc (col (f j)) (cfit _) hz
      have cy := ((colData (f j)).2.2.2 _).mp (finish_mem (A.paths (f j)))
      have cr := ((retData (t j)).2.2 _).mp (start_mem (B.paths (t j)))
      apply join_clips (colData _).2.2 (retData _).2 hy _ hx _ (ca _) (ua _)
        (fun z hl h ↦ (below j hl).not_ge h.1) (route_graph_mono le_sup_left path)
      · by_contra! rev
        have low := below j ly
        have st := clean_col_stable ord (S.colsClean _ (cfit (f j)) (lowIdx S)).2
        have contra := st hy cy.1 rev.le (show residualTime b y ≤ S.median (lowIdx S)-1 by omega)
        have lo := cy.2.1
        change S.median (lowIdx S) ≤ _ at lo
        omega
      · by_contra! rev
        exact (below j (boxSub j hz)).not_ge (cr.2.1.trans (time_mono ord _ cr.1 hx rev.le))
    choose walks hw hs using build
    exact ⟨walks,hw,pack_three F.cols U layer (f.trans col) (t.trans ret) walks dis hs⟩
  · intro f t
    let box := boxes.upper
    let layer j := zone F (box j) s S.col width
    have chosen (j) : boxes.Chosen (box j) := Or.inl ⟨j,rfl⟩
    obtain ⟨layerSub,boxSub,dis⟩ := layer_data boxes box _ chosen boxes.upperFits
      (fun _ _ h ↦ (boxes.separated _ _ h).1)
    have above (j) {x} (hx : x ∈ layer j) := up x (layerSub j hx)
    have build (j : Fin s) : ∃ W : DirWalk G,
        (W.start=(B.paths (f j)).finish ∧ W.finish=(A.paths (t j)).start ∧
          ∀ x ∈ W.verts.tail.dropLast, x ∉ middleBand S) ∧ ∀ x ∈ W.verts,
          x ∈ (U.paths (ret (f j))).verts ∨ x ∈ layer j ∨ x ∈ (F.cols.paths (col (t j))).verts := by
      obtain ⟨x,hx,hz⟩ := (retData (f j)).1 _ (chosen j)
      obtain ⟨bf,lc,rc⟩ := boxes.fits _ (chosen j)
      have room := boxes.upperFits j
      obtain ⟨_,⟨y,hy,ly,path⟩⟩ := zone_bridges F (box := box j) (s := s) (by dsimp [box]; have := room.1; omega)
        (by have h := bf.2.2.1; omega) lc rc (col (t j)) (cfit _) hz
      have cr := ((retData (f j)).2.2 _).mp (finish_mem (B.paths (f j)))
      have cy := ((colData (t j)).2.2.2 _).mp (start_mem (A.paths (t j)))
      apply join_clips (retData _).2 (colData _).2.2 hx _ hy _ (ua _) (ca _)
        (fun z hl h ↦ (above j hl).not_ge h.2) (route_graph_mono le_sup_left path)
      · by_contra! rev
        exact (above j (boxSub j hz)).not_ge ((time_mono ord _ hx cr.1 rev.le).trans cr.2.2)
      · by_contra! rev
        have st := clean_col_stable ord (S.colsClean _ (cfit (t j)) (highIdx S)).1
        exact (above j ly).not_ge (st cy.1 hy rev.le cy.2.2)
    choose walks hw hs using build
    exact ⟨walks,hw,pack_three U F.cols layer (f.trans ret) (t.trans col) walks dis hs⟩
end Pairings

private noncomputable def hits {m : ℕ} (A : Linkage D m) (l : List V) :=
  Finset.univ.filter (fun j ↦ ∃ x ∈ l, x ∈ (A.paths j).verts)

private theorem mem_hits {m : ℕ} {A : Linkage D m} {l : List V} {j} :
    j ∈ hits A l ↔ ∃ x ∈ l, x ∈ (A.paths j).verts := by simp [hits]

private abbrev PoolDisjoint {n m : ℕ} (A : Linkage D n) (B : Linkage D m) :=
  ∀ i j, ¬ Meets (A.paths i) (B.paths j)

private theorem swap_disjoint {n m : ℕ} {A : Linkage D n} {B : Linkage D m} (h : PoolDisjoint A B) :
    PoolDisjoint B A := fun i j ⟨x,hx,hy⟩ ↦ h j i ⟨x,hy,hx⟩

private abbrev Kset (n k : ℕ) := {I : Finset (Fin n) // I.card=k}

private abbrev Outcome (u s : ℕ) := Bool × Kset (u+s) u × Kset (u+s) s

private def Won {u s : ℕ} (X Y : Linkage D (u+s)) (win : Kset (u+s) u) (res : Kset (u+s) s)
    (Q : DirPath D) : Prop :=
  hits X Q.verts = win.val ∧ (hits Y Q.verts).card < u ∧ Disjoint res.val (hits Y Q.verts) ∧
    ∃ j ∈ win.val, Q.finish ∈ (X.paths j).verts ∧ Q.verts.dropLast.Disjoint (X.paths j).verts

private theorem wins_last {u s : ℕ} (X Y : Linkage D (u+s)) {Q : DirPath D} {l : List V} {x : V}
    (apart : PoolDisjoint X Y) (snoc : Q.verts = l++[x])
    (oldX : (hits X l).card < u) (oldY : (hits Y l).card < u) (now : u ≤ (hits X Q.verts).card) :
    ∃ (win : Kset (u+s) u) (res : Kset (u+s) s), Won X Y win res Q := by
  classical
  obtain ⟨j,hj,old⟩ := Finset.exists_mem_notMem_of_card_lt_card (oldX.trans_le now)
  have xj : x ∈ (X.paths j).verts := by
    obtain ⟨v,hv,hjv⟩ := mem_hits.mp hj
    rw [snoc,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (fun h ↦ (old (mem_hits.mpr ⟨v,h,hjv⟩)).elim) (fun e ↦ e ▸ hjv)
  have sub : hits X Q.verts ⊆ insert j (hits X l) := by
    intro k hk
    obtain ⟨v,hv,hk⟩ := mem_hits.mp hk
    rw [snoc,List.mem_append,List.mem_singleton] at hv
    rcases hv with hl|rfl
    · exact Finset.mem_insert_of_mem (mem_hits.mpr ⟨v,hl,hk⟩)
    · exact Finset.mem_insert.mpr (Or.inl (unique_row X hk xj))
  have size := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  have winSize : (hits X Q.verts).card = u := by omega
  have other : hits Y Q.verts ⊆ hits Y l := by
    intro k hk
    obtain ⟨v,hv,hk⟩ := mem_hits.mp hk
    rw [snoc,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (fun hl ↦ mem_hits.mpr ⟨v,hl,hk⟩) (fun e ↦ (apart j k ⟨x,xj,e ▸ hk⟩).elim)
  have few := (Finset.card_le_card other).trans_lt oldY
  obtain ⟨res,hr,card⟩ := Finset.exists_subset_card_eq (s := (hits Y Q.verts)ᶜ)
    (n := s) (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  refine ⟨⟨_,winSize⟩,⟨res,card⟩,rfl,few,Finset.disjoint_left.mpr (fun _ h ↦ Finset.mem_compl.mp (hr h)),
    j,hj,?_,?_⟩
  · change Q.verts.getLast _ ∈ _
    simpa [snoc] using xj
  · rw [snoc,List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
    exact fun _ hv h ↦ old (mem_hits.mpr ⟨_,hv,h⟩)

/-- Stop the horizontal at the first prefix hitting the quota in either pool. -/
private theorem prefix_outcome {u s : ℕ} (hu : 0<u) (X Y : Linkage D (u+s)) (P : DirPath D)
    (apart : PoolDisjoint X Y) (meets : ∀ j, Meets P (X.paths j)) :
    ∃ color : Outcome u s, ∃ Q : DirPath D, Q.verts.IsPrefix P.verts ∧
      (if color.1 then Won X Y color.2.1 color.2.2 Q else Won Y X color.2.1 color.2.2 Q) := by
  classical
  let ready (n : ℕ) := u ≤ (hits X (P.verts.take n)).card ∨ u ≤ (hits Y (P.verts.take n)).card
  have all : hits X P.verts = Finset.univ := Finset.eq_univ_of_forall (fun j ↦ mem_hits.mpr (meets j))
  have finish : ready P.verts.length := Or.inl (by simp [all])
  let ex : ∃ n, ready n := ⟨_,finish⟩
  have le := Nat.find_min' ex finish
  have reached := Nat.find_spec ex
  have no {m : ℕ} (hm : m < Nat.find ex) := Nat.find_min ex hm
  generalize eq : Nat.find ex = n at reached le no
  cases n with
  | zero =>
    have empty (A : Linkage D (u+s)) : hits A [] = ∅ := by ext; simp [hits]
    simp [ready,empty,hu.ne'] at reached
  | succ k =>
    have hk : k < P.verts.length := by omega
    let l := P.verts.take (k+1)
    let pre := P.verts.take_prefix (k+1)
    have snoc : l = P.verts.take k ++ [P.verts[k]] := (List.take_concat_get' ..).symm
    have ne : l ≠ [] := by rw [snoc]; simp [P.nonempty]
    let Q : DirPath D := ⟨⟨l,ne,P.chain.infix pre.isInfix⟩,pre.isInfix.nodup P.nodup⟩
    have small := no (show k < k+1 by omega)
    simp only [ready,not_or,not_le] at small
    rcases reached with h|h
    · obtain ⟨w,z,h⟩ := wins_last X Y (Q := Q) apart snoc small.1 small.2 h
      exact ⟨(true,w,z),Q,pre,h⟩
    · obtain ⟨w,z,h⟩ := wins_last Y X (Q := Q) (swap_disjoint apart) snoc small.2 small.1 h
      exact ⟨(false,w,z),Q,pre,h⟩

private theorem homogeneous_prefix {u s W : ℕ} {X Y : Linkage D (u+s)} (hu : 0<u) (hw : 0<W)
    (T : Linkage D (middleCount u W s)) (apart : PoolDisjoint X Y) (meets : ∀ i j, Meets (T.paths i) (X.paths j)) :
    ∃ (color : Outcome u s) (pick : Fin W ↪o Fin (middleCount u W s)), ∀ i,
      ∃ Q : DirPath D, Q.verts.IsPrefix (T.paths (pick i)).verts ∧
      (if color.1 then Won X Y color.2.1 color.2.2 Q else Won Y X color.2.1 color.2.2 Q) := by
  classical
  choose color h using fun i ↦ prefix_outcome hu X Y (T.paths i) apart (meets i)
  have pos : 0 < middleCount u W s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hw)
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  let inst : Nonempty (Outcome u s) := ⟨color ⟨0,pos⟩⟩
  have enough : Fintype.card (Outcome u s)*W ≤ Fintype.card (Fin (middleCount u W s)) := by
    simp [Outcome,Kset,middleCount,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨v,hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color enough
  obtain ⟨p,hp⟩ := take_labels _ hv
  exact ⟨v,p,fun i ↦ ((Finset.mem_filter.mp (hp i)).2 : color (p i) = v) ▸ h (p i)⟩

private abbrev SubResult {u s W : ℕ} (P : Linkage D u) (T : Linkage D W) (M : Linkage D s)
    (G : Digraph V) (Z : Set V) := OrderedSelection P T M ∧ T.arcGraph ≤ G ∧ ∀ x, T.UsesVertex x → x ∈ Z

private abbrev SparseWin {h g u s W N : ℕ} (X : Linkage D h) (Y : Linkage D g) (H : Linkage D N)
    (pool : Finset (Fin h)) (opp : Finset (Fin g)) (L : Linkage D u) (T : Linkage D W) (M : Linkage D s) :=
  (SelectedFrom M Y opp ∧ ∃ hit ⊆ pool, hit.card=u ∧ SelectedFrom L X hit ∧
    ∀ i, (pool.filter fun j ↦ Meets (T.paths i) (X.paths j)) = hit ∧
      (opp.filter fun j ↦ Meets (T.paths i) (Y.paths j)).card < u) ∧
  ∃ pick : Fin W ↪ Fin N, ∀ i, (T.paths i).verts.IsPrefix (H.paths (pick i)).verts ∧
    ∃ j, (T.paths i).finish ∈ (L.paths j).verts ∧ (T.paths i).verts.dropLast.Disjoint (L.paths j).verts

private theorem hit_map {h m : ℕ} (X : Linkage D h) (e : Fin m ↪ Fin h) (P : DirPath D) :
    ((Finset.univ.map e).filter fun j ↦ Meets P (X.paths j)) = (hits (restrict X e) P.verts).map e := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,mem_hits.mpr h,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨_,rfl⟩,(mem_hits (A := restrict X e)).mp hi⟩

private theorem sparse_pack [DecidableEq V] {h g u s W N : ℕ} (X : Linkage D h) (Y : Linkage D g)
    (H : Linkage D N) (c : Fin (u+s) ↪ Fin h) (b : Fin (u+s) ↪ Fin g) (pick : Fin W ↪ Fin N)
    (win : Kset (u+s) u) (res : Kset (u+s) s) (G : Digraph V) (Z : Set V)
    (apart : PoolDisjoint (restrict X c) (restrict Y b))
    (prefixes : ∀ i, ∃ Q : DirPath D, Q.verts.IsPrefix (H.paths (pick i)).verts ∧
      Won (restrict X c) (restrict Y b) win res Q)
    (order : ∀ j i k, i<k → PrecedesOn (X.paths (c j)) (H.paths (pick i)) (H.paths (pick k)))
    (arc : H.arcGraph ≤ G) (zone : ∀ x, H.UsesVertex x → x ∈ Z) :
    ∃ (L : Linkage D u) (T : Linkage D W) (M : Linkage D s), SubResult L T M G Z ∧
      (Subfamily L X ∧ Subfamily M Y) ∧ SparseWin X Y H (Finset.univ.map c) (Finset.univ.map b) L T M := by
  classical
  choose Q pre won using prefixes
  let q := (win.val.orderEmbOfFin win.property).toEmbedding
  let z := (res.val.orderEmbOfFin res.property).toEmbedding
  let L := restrict X (q.trans c)
  let M := restrict Y (z.trans b)
  let T := ofPieces H pick Q (fun i ↦ (pre i).isInfix)
  have inq (j) : q j ∈ win.val := Finset.orderEmbOfFin_mem ..
  have inz (j) : z j ∈ res.val := Finset.orderEmbOfFin_mem ..
  have eqhit (i) := (won i).1
  refine ⟨L,T,M,⟨⟨?_,?_,?_⟩,?_,?_⟩,⟨⟨q.trans c,fun _ ↦ rfl⟩,z.trans b,fun _ ↦ rfl⟩,?_,?_⟩
  · intro j i
    obtain ⟨x,hx,hj⟩ := mem_hits.mp ((eqhit i).symm ▸ inq j)
    exact ⟨x,hj,hx⟩
  · intro j i k h a b hab hbb
    exact order (q j) i k h a b ((pre i).subset hab) ((pre k).subset hbb)
  · rintro x ⟨j,hj⟩
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      exact Finset.disjoint_left.mp (won i).2.2.1 (inz j) (mem_hits.mpr ⟨x,hi,hj⟩)
    · intro l hl
      exact apart (q l) (z j) ⟨x,(hull_iff.mp hl).1,hj⟩
  · rintro x y ⟨i,h⟩
    exact arc ⟨pick i,sub_arc (pre i).isInfix h⟩
  · rintro x ⟨i,h⟩
    exact zone x ⟨pick i,(pre i).subset h⟩
  · refine ⟨⟨z.trans b,fun i ↦ ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩⟩,
      win.val.map c,Finset.map_subset_map.mpr (Finset.subset_univ _),by simp [win.property],
      ⟨q.trans c, fun i ↦ ⟨Finset.mem_map.mpr ⟨_,inq i,rfl⟩,rfl⟩⟩,?_⟩
    intro i
    rw [hit_map,hit_map]
    exact ⟨congrArg (Finset.map c) (eqhit i),by rw [Finset.card_map]; exact (won i).2.1⟩
  · refine ⟨pick,fun i ↦ ⟨pre i,?_⟩⟩
    obtain ⟨k,hk,hx,dis⟩ := (won i).2.2.2
    obtain ⟨j,ej⟩ := (win.val.orderIsoOfFin win.property).surjective ⟨k,hk⟩
    have eq : q j=k := congrArg Subtype.val ej
    refine ⟨j,?_⟩
    change (Q i).finish ∈ (X.paths (c (q j))).verts ∧ _
    change (Q i).finish ∈ (X.paths (c k)).verts at hx
    change (Q i).verts.dropLast.Disjoint (X.paths (c k)).verts at dis
    change _ ∧ (Q i).verts.dropLast.Disjoint (X.paths (c (q j))).verts
    rw [eq]; exact ⟨hx,dis⟩

private abbrev EitherFamily {h g u s : ℕ} (A : Linkage D h) (B : Linkage D g) (L : Linkage D u)
    (M : Linkage D s) := (Subfamily L A ∧ Subfamily M B) ∨ (Subfamily L B ∧ Subfamily M A)

private theorem sparse_case [DecidableEq V] {h g u s W : ℕ} {A : Linkage D h} {B : Linkage D g}
    {H : Linkage D (middleCount u W s)} (hu : 0<u) (hw : 0<W) (G : Digraph V) (Z : Set V)
    {group : Finset (Fin h)} {nb : Finset (Fin g)} (large : u+s ≤ group.card)
    (plenty : nb.card+(u+s) ≤ g)
    (neighbors : ∀ j ∈ group, ∀ i, i ∈ nb ↔ Meets (A.paths j) (B.paths i))
    (met : ∀ j i, Meets (A.paths j) (H.paths i))
    (ao : ∀ j i k, i<k → PrecedesOn (A.paths j) (H.paths i) (H.paths k))
    (bo : ∀ j i k, i<k → PrecedesOn (B.paths j) (H.paths k) (H.paths i))
    (arcs : H.arcGraph ≤ G) (zone : ∀ x, H.UsesVertex x → x ∈ Z) :
    ∃ (L : Linkage D u) (T : Linkage D W) (M : Linkage D s), SubResult L T M G Z ∧ EitherFamily A B L M ∧ SparseSelection A B H group nb L T M := by
  classical
  obtain ⟨cs,hc⟩ := take_labels group large
  obtain ⟨bs,hb⟩ := take_labels nbᶜ (l := u+s) (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  let c := cs.toEmbedding
  let b := bs.toEmbedding
  let cols := Finset.univ.map c
  let rets := Finset.univ.map b
  have colSub : cols ⊆ group := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact hc i
  have retSub : Disjoint rets nb := by
    apply Finset.disjoint_left.mpr
    rintro _ hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_compl.mp (hb i)
  have apart : PoolDisjoint (restrict A c) (restrict B b) := fun i j hit ↦
    Finset.mem_compl.mp (hb j) ((neighbors _ (hc i) _).mpr hit)
  have meet (i j) : Meets (H.paths i) ((restrict A c).paths j) := by
    obtain ⟨x,hA,hH⟩ := met (c j) i
    exact ⟨x,hH,hA⟩
  obtain ⟨⟨flag,win,res⟩,p,hp⟩ := homogeneous_prefix hu hw H apart meet
  cases flag with
  | true =>
    obtain ⟨L,T,M,result,fam,choice,last⟩ := sparse_pack A B H c b p.toEmbedding win res G Z apart
      hp (fun j i k lt ↦ ao _ _ _ (p.strictMono lt)) arcs zone
    exact ⟨L,T,M,result,Or.inl fam,cols,rets,colSub,retSub,by simp [cols],by simp [rets],
      Or.inl choice,last⟩
  | false =>
    let rev := Fin.revPerm.toEmbedding.trans p.toEmbedding
    obtain ⟨L,T,M,result,fam,choice,last⟩ := sparse_pack B A H b c rev win res G Z (swap_disjoint apart)
      (fun i ↦ hp i.rev) (fun j i k lt ↦ bo _ _ _ (p.strictMono (Fin.rev_lt_rev.mpr lt))) arcs zone
    exact ⟨L,T,M,result,Or.inr fam,cols,rets,colSub,retSub,by simp [cols],by simp [rets],
      Or.inr choice,last⟩

private structure DenseData {h g : ℕ} (A : Linkage D h) (B : Linkage D g) (b : V ⊕ V → ℤ)
    (r : ℕ) (G : Digraph V) (Z : Set V) [Fintype V] [DecidableEq V] : Prop where
  cut : ∀ z, (residualCut b z).card ≤ r
  stable : ∀ j z, (A.paths j).toDirWalk.Avoids (residualCut b z) →
    Stable (A.paths j) (fun x ↦ residualTime b x ≤ z)
  mono : ∀ i, MonotoneOnPath (B.paths i) (residualTime b)
  same : ∀ i j k x y, x ∈ (B.paths i).verts → x ∈ (A.paths j).verts →
    y ∈ (B.paths i).verts → y ∈ (A.paths k).verts → residualTime b x = residualTime b y → j=k
  arcA : A.arcGraph ≤ G
  arcB : B.arcGraph ≤ G
  inA : ∀ x, A.UsesVertex x → x ∈ Z
  inB : ∀ x, B.UsesVertex x → x ∈ Z

/-- Equal-time vertices on one return cannot move between columns. Induct along the
constant stretch, whose successive arcs must all lie on a column. -/
private theorem same_column [Fintype V] [DecidableEq V] {F : AlternatingFence D a c}
    {U : Linkage D r} {b : V ⊕ V → ℤ} (o : IsOrdering U F.cols.arcGraph b)
    {i : Fin r} {j k : Fin c} {x y : V} (hx : x ∈ (U.paths i).verts) (cx : x ∈ (F.cols.paths j).verts)
    (hy : y ∈ (U.paths i).verts) (cy : y ∈ (F.cols.paths k).verts) (eq : residualTime b x = residualTime b y) :
    j=k := by
  let P := U.paths i
  have keep {s t : ℕ} (hs : s<P.verts.length) (ht : t<P.verts.length) (st : s≤t) (j : Fin c)
      (h : P.verts[s] ∈ (F.cols.paths j).verts) (e : residualTime b P.verts[s]=residualTime b P.verts[t]) :
      P.verts[t] ∈ (F.cols.paths j).verts := by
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
        have used : F.cols.arcGraph.Adj P.verts[t] P.verts[t+1] := by
          by_contra off
          exact (leg.2.2.2 off |>.trans_le leg.2.2.1).ne (eq'.symm.trans e)
        obtain ⟨l,arc⟩ := used
        obtain rfl := unique_row F.cols (arc_pos arc).1 prior
        exact (arc_pos arc).2.1
      · exact h
  obtain ⟨s,hs,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hy
  rcases le_total s t with st|ts
  · exact unique_row F.cols (keep hs ht st j cx eq) cy
  · exact unique_row F.cols cx (keep ht hs ts k cy eq.symm)

private theorem contact_min [Fintype V] {b : V ⊕ V → ℤ} {P Q : DirPath D} (hit : Meets P Q) :
    ∃ m, IsLeast (residualTime b '' {x | x ∈ P.verts ∧ x ∈ Q.verts}) m := by
  classical
  let vals := ((Finset.univ : Finset V).filter fun x ↦ x ∈ P.verts ∧ x ∈ Q.verts).image (residualTime b)
  have mem (z) : z ∈ vals ↔ z ∈ residualTime b '' {x | x ∈ P.verts ∧ x ∈ Q.verts} := by
    simp [vals,Set.mem_image]
  obtain ⟨x,hx,hy⟩ := hit
  let ne : vals.Nonempty := ⟨_,(mem _).mpr ⟨x,⟨hx,hy⟩,rfl⟩⟩
  exact ⟨vals.min' ne,(mem _).mp (vals.min'_mem ne),fun z hz ↦ Finset.min'_le _ _ ((mem z).mpr hz)⟩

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

section Dense
variable [Fintype V] [DecidableEq V] {h g u W s size : ℕ} {A : Linkage D h} {B : Linkage D g}
variable {b : V ⊕ V → ℤ} {G : Digraph V} {Z : Set V} {group : Finset (Fin h)} {nb : Finset (Fin g)}

private theorem make_list (data : DenseData A B b r G Z) (lg : size ≤ group.card)
    (deg : denseDegree u W s ≤ nb.card)
    (neighbors : ∀ j ∈ group, ∀ i, i ∈ nb ↔ Meets (A.paths j) (B.paths i))
    (ram : RamseySize size (denseDegree u W s) (homogeneousLength r u W s)) :
    Nonempty (RamseyList A B b group nb r u W s) := by
  classical
  let H := homogeneousLength r u W s
  let p := denseDegree u W s
  have hH : 3 ≤ H := le_max_left ..
  obtain ⟨col,hc⟩ := take_labels group lg
  obtain ⟨ret,hr⟩ := take_labels nb deg
  have hits (i : Fin p) (j : Fin size) : Meets (B.paths (ret i)) (A.paths (col j)) := by
    obtain ⟨x,hx,hy⟩ := (neighbors _ (hc j) _).mp (hr i)
    exact ⟨x,hy,hx⟩
  choose val hval using fun i j ↦ contact_min (b := b) (hits i j)
  obtain ⟨sub,pattern,eq⟩ := ram (fun j l i k ↦ compare (val i j) (val k l))
  let f (i) (j : Fin H) := val i (sub j)
  have hom : Homogeneous f := by
    intro j l j' l' h h' i k
    exact congrFun (congrFun ((eq j l h).trans (eq j' l' h').symm) i) k
  have distinct (i) : Function.Injective (f i) := by
    intro j k same
    obtain ⟨x,⟨hx,cx⟩,ex⟩ := (hval i (sub j)).1
    obtain ⟨y,⟨hy,cy⟩,ey⟩ := (hval i (sub k)).1
    exact sub.injective (col.injective (data.same (ret i) _ _ x y hx cx hy cy
      (ex.trans (same.trans ey.symm))))
  obtain ⟨e,inc,eh,ordered⟩ := orient f (by omega)
    (m := u*(W+s)) (by dsimp [p,denseDegree]; rw [Nat.mul_assoc]) distinct hom
  let first : Fin H := ⟨0,by omega⟩
  let last : Fin H := ⟨H-1,by omega⟩
  let v (i j) := f i (e j)
  refine ⟨⟨e.toEmbedding.trans (sub.toEmbedding.trans col.toEmbedding),ret.toEmbedding,
    fun j ↦ hc _, hr, v, fun i j ↦ hval i _, fun i ↦ (distinct i).comp e.injective,
    eh,inc,ordered,fun i ↦ v (inc i) first, fun i ↦ v (inc i) last,?_⟩⟩
  intro i
  exact ⟨⟨⟨first,rfl⟩,fun _ ⟨j,hj⟩ ↦ hj ▸ (ordered i).monotone (show first≤j from Nat.zero_le _)⟩,
    ⟨⟨last,rfl⟩,fun _ ⟨j,hj⟩ ↦ hj ▸ (ordered i).monotone (show j≤last by change j.val ≤ H-1; omega)⟩⟩

private theorem good_columns (data : DenseData A B b r G Z) {k m want : ℕ} (list : Fin m ↪ Fin h)
    (lo hi : Fin k → ℤ) (room : 2*k*r+want ≤ m) :
    ∃ keep : Fin want ↪ Fin m, ∀ j i, GoodAt (A.paths (list (keep j))) b (lo i) (hi i) := by
  classical
  let X (i) := residualCut b (lo i-1) ∪ residualCut b (hi i)
  let E := Finset.univ.biUnion X
  have small : E.card ≤ 2*k*r := by
    have le := Finset.card_biUnion_le_card_mul Finset.univ X (r+r) (fun i _ ↦
      (Finset.card_union_le ..).trans (Nat.add_le_add (data.cut _) (data.cut _)))
    simp only [Finset.card_univ,Fintype.card_fin,Nat.mul_add] at le
    rwa [Nat.mul_assoc,show 2*(k*r) = k*r+k*r by omega]
  let ok (j : Fin m) := (A.paths (list j)).toDirWalk.Avoids E
  have bad : (Finset.univ.filter fun j ↦ ¬ok j).card ≤ 2*k*r := (bad_paths (restrict A list) E).trans small
  have parts := (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not ok
  simp only [Finset.card_univ,Fintype.card_fin] at parts
  have size : want ≤ (Finset.univ.filter ok).card :=
    (show ∀ a b n, n+want≤m → b≤n → a+b=m → want≤a by omega) _ _ _ room bad parts
  obtain ⟨keep,hk⟩ := take_labels _ size
  refine ⟨keep.toEmbedding,fun j i ↦ ?_⟩
  have avo := (Finset.mem_filter.mp (hk j)).2
  have avoid (v) (hv : v ∈ (A.paths (list (keep j))).verts) : v ∉ X i := fun he ↦
    avo v hv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)
  exact ⟨fun v hv hh ↦ avoid v hv (Finset.mem_union_left _ hh),
    fun v hv hh ↦ avoid v hv (Finset.mem_union_right _ hh)⟩

end Dense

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

private theorem pieces_in_graph {G : Digraph V} {l m : ℕ} {P : Linkage D m} {Q : Linkage D l}
    (e : Fin l → Fin m) (h : ∀ i, (Q.paths i).IsSubpath (P.paths (e i))) (arc : P.arcGraph ≤ G) :
    Q.arcGraph ≤ G := by
  rintro x y ⟨i,hi⟩
  exact arc ⟨e i,sub_arc (h i) hi⟩

private theorem pieces_in_set {Z : Set V} {l m : ℕ} {P : Linkage D m} {Q : Linkage D l}
    (e : Fin l → Fin m) (h : ∀ i, (Q.paths i).IsSubpath (P.paths (e i)))
    (zone : ∀ x, P.UsesVertex x → x ∈ Z) : ∀ x, Q.UsesVertex x → x ∈ Z := by
  rintro x ⟨i,hi⟩
  exact zone x ⟨e i,(h i).sublist.subset hi⟩

section Intervals
variable [Fintype V] [DecidableEq V] {h g u W s : ℕ} {A : Linkage D h} {B : Linkage D g}
variable {b : V ⊕ V → ℤ} {G : Digraph V} {Z : Set V} {group : Finset (Fin h)} {nb : Finset (Fin g)}
variable (Q : RamseyList A B b group nb r u W s)

private abbrev returnEmb := Q.increasing.trans Q.ret
private abbrev timeAt (i : Fin (u*(W+s))) (j : Fin (homogeneousLength r u W s)) := Q.value (Q.increasing i) j

omit [Fintype V] [DecidableEq V] in
private theorem timeBounds (i j) : timeAt Q i j ∈ Set.Icc (Q.lo i) (Q.hi i) :=
  ⟨(Q.extremes i).1.2 ⟨j,rfl⟩,(Q.extremes i).2.2 ⟨j,rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem intervalChoice (hu : 0<u) (hw : 0<W) :
    (∃ pick : Fin (W+s) ↪ Fin (u*(W+s)), ∀ i j, i<j → Q.hi (pick i) < Q.lo (pick j)) ∨
    ∃ (keep : Fin u ↪ Fin (u*(W+s))) (z : ℤ), ∀ i, z ∈ Set.Icc (Q.lo (keep i)) (Q.hi (keep i)) := by
  classical
  have hH : 3 ≤ homogeneousLength r u W s := le_max_left ..
  have non (i) : Q.lo i ≤ Q.hi i := by
    have b := timeBounds Q i ⟨0,by omega⟩
    exact b.1.trans b.2
  have num : (W+s-1)*(u-1) < u*(W+s) := by
    rw [Nat.mul_comm u]
    have h := Nat.mul_lt_mul_of_pos_right (show W+s-1 < W+s by omega) hu
    exact (Nat.mul_le_mul_left _ (Nat.sub_le u 1)).trans_lt h
  rcases DirectedPaths.main.{0}.2.2.2 _ _ _ Q.lo Q.hi non num with ⟨I,hI,dis⟩ | ⟨z,hz⟩
  · left
    obtain ⟨f,hf⟩ := take_labels I (show W+s ≤ I.card by omega)
    have earlier {i j : Fin (W+s)} (ne : i ≠ j) (le : Q.lo (f i) ≤ Q.lo (f j)) :
        Q.hi (f i) < Q.lo (f j) := by
      by_contra! bad
      exact Set.disjoint_left.mp (dis _ (hf i) _ (hf j) (f.injective.ne ne))
        (show Q.lo (f j) ∈ Set.Icc _ _ from ⟨le,bad⟩) ⟨le_rfl,non _⟩
    have inj : Function.Injective (fun i ↦ Q.lo (f i)) := by
      intro i j eq
      by_contra ne
      exact (earlier ne eq.le).not_ge (eq.symm.le.trans (non _))
    obtain ⟨e,he⟩ := sortFn _ inj
    exact ⟨e.toEmbedding.trans f.toEmbedding,fun i j h ↦ earlier (e.injective.ne h.ne) (he h).le⟩
  · right
    obtain ⟨f,hf⟩ := take_labels _ (l := u) (by omega : u ≤ (Finset.univ.filter
      (fun i ↦ Q.lo i ≤ z ∧ z ≤ Q.hi i)).card)
    exact ⟨f.toEmbedding,z,fun i ↦ (Finset.mem_filter.mp (hf i)).2⟩

/-- Use whole columns which avoid both cuts of every traversal interval. On each such
column the upper cut at its first traversal contact bounds the rest of the contact hull. -/
private theorem disjoint_case (data : DenseData A B b r G Z)
    (pick : Fin (W+s) ↪ Fin (u*(W+s))) (sep : ∀ i j, i<j → Q.hi (pick i) < Q.lo (pick j)) :
    ∃ (L : Linkage D u) (T : Linkage D W) (M : Linkage D s), SubResult L T M G Z ∧
      EitherFamily A B L M ∧ DisjointIntervals Q L T M := by
  classical
  let H := homogeneousLength r u W s
  have hh : 3 ≤ H := le_max_left ..
  let front := (Fin.castAddEmb s (n := W)).trans pick
  let tail := (Fin.natAddEmb W (m := s)).trans pick
  let rets := returnEmb Q
  let lo i := Q.lo (front i)
  let hi i := Q.hi (front i)
  have room : 2*W*r+u ≤ H := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨keep,good⟩ := good_columns data Q.col lo hi room
  let c := keep.trans Q.col
  let L := restrict A c
  let M := restrict B (tail.trans rets)
  have obtainClip (i : Fin W) : ∃ P, IsClip P (B.paths (rets (front i))) ((residualTime b) ⁻¹' Set.Icc (lo i) (hi i)) := by
    let j : Fin H := ⟨0,by omega⟩
    obtain ⟨x,⟨hx,_⟩,eq⟩ := (Q.minimum (Q.increasing (front i)) j).1
    exact clip_exists ⟨x,hx,show residualTime b x ∈ Set.Icc _ _ from eq.symm ▸ timeBounds Q (front i) j⟩ (mono_convex (data.mono _) _ _)
  choose path clip using obtainClip
  let e := (Fin.revPerm.toEmbedding.trans front).trans rets
  let T := ofPieces B e (fun i ↦ path i.rev) (fun i ↦ (clip i.rev).1)
  have band {i x} (hx : x ∈ (T.paths i).verts) : residualTime b x ∈ Set.Icc (lo i.rev) (hi i.rev) :=
    ((clip i.rev).2 x |>.mp hx).2
  have later {i : Fin W} {j : Fin s} : Q.hi (front i) < Q.lo (tail j) :=
    sep (i.castAdd s) (j.natAdd W) (by change i.val < W+j.val; omega)
  refine ⟨L,T,M,⟨⟨?_,?_,?_⟩,pieces_in_graph (Q := T) e (fun i ↦ (clip i.rev).1) data.arcB,
    pieces_in_set (Q := T) e (fun i ↦ (clip i.rev).1) data.inB⟩,
    Or.inl ⟨⟨c,fun _ ↦ rfl⟩,tail.trans rets,fun _ ↦ rfl⟩,
    pick,sep,⟨keep,fun j ↦ ⟨rfl,good j⟩⟩,?_,fun _ ↦ rfl⟩
  · intro j i
    obtain ⟨x,⟨hx,hj⟩,eq⟩ := (Q.minimum (Q.increasing (front i.rev)) (keep j)).1
    exact ⟨x,hj,((clip i.rev).2 x).mpr ⟨hx,show residualTime b x ∈ Set.Icc _ _ from eq.symm ▸ timeBounds Q _ _⟩⟩
  · intro j i k hik
    apply precedes
    intro x y hx hxi hy hyk
    by_contra! rev
    have bound := data.stable _ _ (good j k.rev).2 hy hx rev (band hyk).2
    have lt := sep (k.rev.castAdd s) (i.rev.castAdd s) (Fin.rev_lt_rev.mpr hik)
    exact lt.not_ge ((band hxi).1.trans bound)
  · rintro x ⟨j,hj⟩
    constructor
    · rintro ⟨i,hi⟩
      have he := unique_row B (i := rets (tail j)) (k := rets (front i.rev)) hj
        ((clip i.rev).1.sublist.subset hi)
      have impossible := congrArg Fin.val (pick.injective (rets.injective he))
      change W+j.val = i.rev.val at impossible
      omega
    · intro k h
      obtain ⟨hx,⟨y,hy,⟨i,hit⟩,early⟩,_⟩ := hull_iff.mp h
      have up := data.stable _ _ (good k i.rev).2 hy hx early (band hit).2
      have atX := (Q.minimum (Q.increasing (tail j)) (keep k)).2
        (show residualTime b x ∈ residualTime b '' _ from ⟨x,⟨hj,hx⟩,rfl⟩)
      exact (later (i := i.rev) (j := j)).not_ge (((timeBounds Q (tail j) (keep k)).1.trans atX).trans up)
  · intro i
    change IsClip (path i.rev.rev) _ _
    rw [Fin.rev_rev]
    exact clip i

omit [Fintype V] [DecidableEq V] in
private theorem through_point_order (keep : Fin u ↪ Fin (u*(W+s))) (z : ℤ)
    (point : ∀ i, z ∈ Set.Icc (Q.lo (keep i)) (Q.hi (keep i))) {j l : Fin (homogeneousLength r u W s)}
    (jl : j<l) (i k : Fin u) : timeAt Q (keep i) j < timeAt Q (keep k) l := by
  let H := homogeneousLength r u W s
  have hh : 3 ≤ H := le_max_left ..
  let first : Fin H := ⟨0,by omega⟩
  let second : Fin H := ⟨1,by omega⟩
  let last : Fin H := ⟨H-1,by omega⟩
  have fs : first < second := Nat.zero_lt_one
  have sl : second < last := by change 1<H-1; omega
  have fl := fs.trans sl
  have low : timeAt Q (keep i) first = Q.lo (keep i) :=
    le_antisymm (by
      obtain ⟨j,eq⟩ := (Q.extremes (keep i)).1.1
      exact eq ▸ (Q.ordered (keep i)).monotone (show first ≤ j from Nat.zero_le _))
      (timeBounds Q _ _).1
  have high : timeAt Q (keep k) last = Q.hi (keep k) :=
    le_antisymm (timeBounds Q _ _).2 (by
      obtain ⟨j,eq⟩ := (Q.extremes (keep k)).2.1
      exact eq ▸ (Q.ordered (keep k)).monotone (show j≤last by change j.val ≤ H-1; omega))
  have comp (a d : Fin H) (lt : a<d) : compare (timeAt Q (keep i) j) (timeAt Q (keep k) l) =
      compare (timeAt Q (keep i) a) (timeAt Q (keep k) d) := Q.homogeneous _ _ _ _ jl lt _ _
  rcases lt_trichotomy (timeAt Q (keep i) j) (timeAt Q (keep k) l) with ok|eq|gt
  · exact ok
  · have late (d : Fin H) (h : first<d) := compare_eq_iff_eq.mp
        ((comp first d h).symm.trans (compare_eq_iff_eq.mpr eq))
    exact ((Q.ordered (keep k) sl).ne ((late second fs).symm.trans (late last fl))).elim
  · have far := compare_gt_iff_gt.mp ((comp first last fl).symm.trans (compare_gt_iff_gt.mpr gt))
    rw [low,high] at far
    exact (far.not_ge ((point i).1.trans (point k).2)).elim

end Intervals

private theorem minmax_range {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) :
    ∃ lo hi, IsLeast (Set.range f) lo ∧ IsGreatest (Set.range f) hi := by
  classical
  let X := Finset.univ.image f
  have eq : (X : Set ℤ) = Set.range f := by ext z; simp [X]
  have ne : X.Nonempty := ⟨_,Finset.mem_image_of_mem f (Finset.mem_univ (Classical.arbitrary I))⟩
  rw [←eq]
  exact ⟨X.min' ne,X.max' ne,⟨X.min'_mem ne,fun z hz ↦ Finset.min'_le X z hz⟩,
    X.max'_mem ne,fun z hz ↦ Finset.le_max' X z hz⟩

section Common
variable [Fintype V] [DecidableEq V] {h g u W s : ℕ} {A : Linkage D h} {B : Linkage D g}
variable {b : V ⊕ V → ℤ} {G : Digraph V} {Z : Set V} {group : Finset (Fin h)} {nb : Finset (Fin g)}

/-- A good column in each successive group supplies the traversal between its group
extrema. Contacts on reserved columns have larger values than the entire longitudinal hull. -/
private theorem common_case (Q : RamseyList A B b group nb r u W s) (data : DenseData A B b r G Z)
    (hu : 0<u) (keep : Fin u ↪ Fin (u*(W+s))) (point : ℤ)
    (contains : ∀ i, point ∈ Set.Icc (Q.lo (keep i)) (Q.hi (keep i))) :
    ∃ (L : Linkage D u) (T : Linkage D W) (M : Linkage D s), SubResult L T M G Z ∧
      EitherFamily A B L M ∧ CommonPoint Q L T M := by
  classical
  let d := 2*r+1
  let H := homogeneousLength r u W s
  have room : W*d+s ≤ H := (le_max_right ..).trans (le_max_right ..)
  let block (i : Fin W) := Set.Ico (i.val*d) ((i.val+1)*d)
  have split (i : Fin W) : i.val*d+d ≤ W*d := by
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right d (show i.val+1 ≤ W from i.isLt)
  let f (i : Fin W) := shift (i.val*d) (m := d) (n := H) (by have := split i; omega)
  have inBlock (i : Fin W) (j : Fin d) : (f i j).val ∈ block i := by
    change i.val*d ≤ i.val*d+j.val ∧ i.val*d+j.val < (i.val+1)*d
    rw [Nat.add_mul,Nat.one_mul]; omega
  have before {i k : Fin W} (lt : i<k) {p q : Fin H} (hp : p.val ∈ block i) (hq : q.val ∈ block k) :
      p<q := hp.2.trans_le ((Nat.mul_le_mul_right d lt).trans hq.1)
  let val i (j : Fin H) := timeAt Q (keep i) j
  have sorted {j l : Fin H} (lt : j<l) (i k) : val i j < val k l := through_point_order Q keep point contains lt i k
  let vals (i : Fin W) : Set ℤ := {z | ∃ (t : Fin u) (l : Fin H), l.val ∈ block i ∧ val t l = z}
  have extrema (i) : ∃ lo hi, IsLeast (vals i) lo ∧ IsGreatest (vals i) hi := by
    let val' (x : Fin u × Fin d) := val x.1 (f i x.2)
    let inst : Nonempty (Fin u × Fin d) := ⟨⟨0,hu⟩,⟨0,Nat.succ_pos _⟩⟩
    have eq : vals i = Set.range val' := by
      ext z
      constructor
      · rintro ⟨t,l,hl,rfl⟩
        have hr : l.val ∈ Set.Ico (i.val*d) (i.val*d+d) := by
          simpa only [block,Nat.add_mul,Nat.one_mul] using hl
        obtain ⟨j,rfl⟩ := of_range (n := H) (by have := split i; omega : i.val*d+d ≤ H) hr
        exact ⟨(t,j),rfl⟩
      · rintro ⟨⟨t,j⟩,rfl⟩
        exact ⟨t,f i j,inBlock i j,rfl⟩
    rw [eq]
    exact minmax_range val'
  choose lo hi sizes using extrema
  have separated {i k : Fin W} (ik : i<k) : hi i < lo k := by
    obtain ⟨x,l,hl,eq₁⟩ := (sizes i).2.1
    obtain ⟨y,m,hm,eq₂⟩ := (sizes k).1.1
    exact eq₁ ▸ eq₂ ▸ sorted (before ik hl hm) x y
  have good (i : Fin W) : ∃ j : Fin H, j.val ∈ block i ∧ GoodAt (A.paths (Q.col j)) b (lo i) (hi i) := by
    obtain ⟨e,he⟩ := good_columns data ((f i).toEmbedding.trans Q.col) (fun _ : Fin 1 ↦ lo i)
      (fun _ ↦ hi i) (want := 1) (by dsimp [d]; omega)
    exact ⟨f i (e 0),inBlock ..,he 0 0⟩
  choose c inside valid using good
  let ce : Fin W ↪ Fin H := ⟨c,(show StrictMono c from fun i j lt ↦ before lt (inside i) (inside j)).injective⟩
  let tail := (shift (W*d) room).toEmbedding
  have after (i : Fin W) {j : Fin H} (hj : j.val ∈ block i) (k : Fin s) : j < tail k := by
    change j.val < W*d+k.val
    have hi := hj.2
    change j.val < (i.val+1)*d at hi
    rw [Nat.add_mul,Nat.one_mul] at hi
    have := split i; omega
  let cols : Fin (W+s) ↪ Fin H := ⟨Fin.append c tail,
    Fin.append_injective_iff.mpr ⟨ce.injective,tail.injective,fun i j ↦ (after i (inside i) j).ne⟩⟩
  have left (i : Fin W) : cols (i.castAdd s) = c i := Fin.append_left ..
  have right (j : Fin s) : cols (j.natAdd W) = tail j := Fin.append_right ..
  let ret := keep.trans (returnEmb Q)
  let L := restrict B ret
  let M := restrict A (tail.trans Q.col)
  have cell (i : Fin W) (k : Fin u) : ∃ x ∈ (A.paths (Q.col (c i))).verts,
      x ∈ (L.paths k).verts ∧ residualTime b x ∈ Set.Icc (lo i) (hi i) := by
    obtain ⟨x,⟨hx,hj⟩,eq⟩ := (Q.minimum (Q.increasing (keep k)) (c i)).1
    have hv : residualTime b x ∈ vals i := ⟨k,c i,inside i,eq.symm⟩
    exact ⟨x,hj,hx,(sizes i).1.2 hv,(sizes i).2.2 hv⟩
  have getPath (i) : ∃ P, IsClip P (A.paths (Q.col (c i))) ((residualTime b) ⁻¹' Set.Icc (lo i) (hi i)) := by
    obtain ⟨x,hx,_,hv⟩ := cell i ⟨0,hu⟩
    exact clip_exists ⟨x,hx,hv⟩ (cut_convex (data.stable _ _ (valid i).1) (data.stable _ _ (valid i).2))
  choose path clip using getPath
  let T := ofPieces A (ce.trans Q.col) path (fun i ↦ (clip i).1)
  have band {i x} (hx : x ∈ (T.paths i).verts) : residualTime b x ∈ Set.Icc (lo i) (hi i) :=
    ((clip i).2 x |>.mp hx).2
  refine ⟨L,T,M,⟨⟨?_,?_,?_⟩,pieces_in_graph (Q := T) (ce.trans Q.col) (fun i ↦ (clip i).1) data.arcA,
    pieces_in_set (Q := T) (ce.trans Q.col) (fun i ↦ (clip i).1) data.inA⟩,
    Or.inr ⟨⟨ret,fun _ ↦ rfl⟩,tail.trans Q.col,fun _ ↦ rfl⟩,
    keep,point,fun i ↦ ⟨contains i,rfl⟩,fun _ _ lt ↦ sorted lt,cols,?_,?_⟩
  · intro k i
    obtain ⟨x,hx,hk,hit⟩ := cell i k
    exact ⟨x,hk,((clip i).2 x).mpr ⟨hx,hit⟩⟩
  · intro k i j h
    apply precedes
    intro x y hx hi hy hj
    by_contra! rev
    have le := data.mono (ret k) hy hx rev
    exact (separated h).not_ge (((band hj).1.trans le).trans (band hi).2)
  · rintro x ⟨j,hj⟩
    constructor
    · rintro ⟨i,hit⟩
      exact (after i (inside i) j).ne (Q.col.injective (unique_row A ((clip i).1.sublist.subset hit) hj))
    · intro k hit
      obtain ⟨hx,_,y,hy,⟨i,yi⟩,le⟩ := hull_iff.mp hit
      obtain ⟨t,l,hl,eq⟩ := (sizes i).2.1
      have lt := sorted (after i hl j) t k
      have minX := (Q.minimum (Q.increasing (keep k)) (tail j)).2
        (show residualTime b x ∈ residualTime b '' _ from ⟨x,⟨hx,hj⟩,rfl⟩)
      exact lt.not_ge (minX.trans (((data.mono (ret k) hx hy le).trans (band yi).2).trans_eq eq.symm))
  · intro i
    dsimp only
    rw [left]
    exact ⟨inside i,lo i,hi i,(sizes i).1,(sizes i).2,valid i,clip i⟩
  · intro j
    dsimp only
    rw [right]
    exact ⟨Nat.le_add_right ..,rfl⟩

end Common

private theorem data_from_clips [Fintype V] [DecidableEq V] {h g : ℕ} {A : Linkage D h}
    {B : Linkage D g} {F : AlternatingFence D a c} {U : Linkage D r} {b : V ⊕ V → ℤ} {Z : Set V}
    (ord : IsOrdering U F.cols.arcGraph b) (col : Fin h ↪ Fin c) (ret : Fin g ↪ Fin r)
    (ac : ∀ j, IsClip (A.paths j) (F.cols.paths (col j)) Z)
    (bc : ∀ i, IsClip (B.paths i) (U.paths (ret i)) Z) :
    DenseData A B b r (F.arcGraph ⊔ U.arcGraph) Z where
  cut z := (ord.2.2 z).1
  stable j _ avoid := stable_of_avoids ord _ (fun edge ↦ ⟨col j,sub_arc (ac j).1 edge⟩) avoid
  mono i _ _ hx hy le := time_mono ord (ret i) ((bc i).1.sublist.subset hx) ((bc i).1.sublist.subset hy)
    ((sub_pos (bc i).1 hx hy).mp le)
  same i j k _ _ hx cx hy cy eq := col.injective (same_column ord ((bc i).1.sublist.subset hx)
    ((ac j).1.sublist.subset cx) ((bc i).1.sublist.subset hy) ((ac k).1.sublist.subset cy) eq)
  arcA := pieces_in_graph col (fun j ↦ (ac j).1) (le_trans (show F.cols.arcGraph ≤ F.arcGraph from le_sup_right) le_sup_left)
  arcB := pieces_in_graph ret (fun i ↦ (bc i).1) le_sup_right
  inA x := fun ⟨j,hx⟩ ↦ ((ac j).2 x |>.mp hx).2
  inB x := fun ⟨i,hx⟩ ↦ ((bc i).2 x |>.mp hx).2

private theorem select_traversals [Fintype V] [DecidableEq V] {h u W s size : ℕ} {A : Linkage D h}
    {B : Linkage D (keptCount u W s)} {H : Linkage D (middleCount u W s)} {b : V ⊕ V → ℤ}
    {G : Digraph V} {Z : Set V} (hu : 0<u) (hw : 0<W)
    (minimum : u+s ≤ size) (ram : RamseySize size (denseDegree u W s) (homogeneousLength r u W s))
    (many : size * 2^(keptCount u W s) ≤ h) (data : DenseData A B b r G Z)
    (met : ∀ j i, Meets (A.paths j) (H.paths i))
    (ao : ∀ j i k, i<k → PrecedesOn (A.paths j) (H.paths i) (H.paths k))
    (bo : ∀ j i k, i<k → PrecedesOn (B.paths j) (H.paths k) (H.paths i))
    (arc : H.arcGraph ≤ G) (zone : ∀ x, H.UsesVertex x → x ∈ Z) :
    TraversalSelection G Z A B H b r u W s size := by
  classical
  let label (j : Fin h) := Finset.univ.filter fun i ↦ Meets (A.paths j) (B.paths i)
  obtain ⟨nb,big⟩ := Fintype.exists_le_card_fiber_of_mul_le_card label (n := size)
    (by simpa [Fintype.card_finset,Nat.mul_comm] using many)
  let group := Finset.univ.filter fun j ↦ label j = nb
  have neighbors (j) (hj : j ∈ group) (i) : i ∈ nb ↔ Meets (A.paths j) (B.paths i) := by
    rw [←(Finset.mem_filter.mp hj).2]
    simp [label]
  refine ⟨group,nb,big,neighbors,?_⟩
  by_cases deg : denseDegree u W s ≤ nb.card
  · obtain ⟨Q⟩ := make_list data big deg neighbors ram
    rcases intervalChoice Q hu hw with ⟨pick,sep⟩|⟨keep,z,point⟩
    · obtain ⟨L,T,M,⟨result,arcs,uses⟩,fam,out⟩ := disjoint_case Q data pick sep
      exact ⟨L,T,M,result,fam,arcs,uses,Or.inr ⟨deg,Q,Or.inl out⟩⟩
    · obtain ⟨L,T,M,⟨result,arcs,uses⟩,fam,out⟩ := common_case Q data hu keep z point
      exact ⟨L,T,M,result,fam,arcs,uses,Or.inr ⟨deg,Q,Or.inr out⟩⟩
  · have plenty : nb.card+(u+s) ≤ keptCount u W s := Nat.add_le_add_right (le_of_not_ge deg) _
    obtain ⟨L,T,M,⟨result,arcs,uses⟩,fam,out⟩ := sparse_case hu hw G Z (minimum.trans big)
      plenty neighbors met ao bo arc zone
    exact ⟨L,T,M,result,fam,arcs,uses,Or.inl ⟨lt_of_not_ge deg,out⟩⟩

private theorem strict_gaps [Fintype V] [DecidableEq V] {F : AlternatingFence D (6*n) (3*n)}
    {k s h u W size height width : ℕ} {U sel : Linkage D r} {R : Linkage D n} {bF bJ : V ⊕ V → ℤ}
    (S : Samples F bF r (middleCount u W s) height width) (anti : StrictAnti S.median)
    (hR : FullReturn F R) (selected : Subfamily sel R) (hm : LexMinimum F sel U)
    (ord : IsOrdering U F.arcGraph bF) (ordJ : IsOrdering U F.cols.arcGraph bJ)
    (close : BoxClosure F k s) (hu : 0<u) (hw : 0<W)
    (heightRoom : (s+1)*(2*s+8) ≤ height) (widthRoom : h+2 ≤ width) (wbox : s ≤ width)
    (budget : s ≤ r) (lim : keptCount u W s+(2*s+1)*(s-1) ≤ r)
    (minimum : u+s ≤ size) (ram : RamseySize size (denseDegree u W s) (homogeneousLength r u W s))
    (many : size * 2^(keptCount u W s) ≤ h) :
    StrictGaps S R U bJ k s h (keptCount u W s) u W size := by
  classical
  have hn : 0 < middleCount u W s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hw)
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  have hh : 0<height := (Nat.mul_pos (Nat.succ_pos s) (by omega)).trans_le heightRoom
  obtain ⟨A,H,middle,met,ao,support⟩ := make_middle S ord anti widthRoom hh hn
  obtain ⟨box⟩ := boxes_exist S s hn budget heightRoom wbox
  refine ⟨A,H,middle,met,ao,box,?_⟩
  by_cases easy : ∃ z, box.Chosen z ∧ s ≤ avoiders F U s z
  · obtain ⟨z,hz,count⟩ := easy
    exact Or.inl ⟨z,hz,close_of_avoiders hR selected hm close (box.fits z hz).1 count⟩
  · have small (z) (hz : box.Chosen z) : avoiders F U s z < s :=
      lt_of_not_ge (fun ge ↦ easy ⟨z,hz,ge⟩)
    have missing := missing_boxes S box U small
    obtain ⟨ret,B,clipped,bo⟩ := collect_returns ord anti box support lim missing
    obtain ⟨⟨col,cl⟩,row,rh⟩ := middle
    obtain ⟨lower,upper⟩ := outer_pairs ord anti box col cl ret clipped
    refine Or.inr ⟨small,missing,ret,B,clipped,bo,lower,upper,?_⟩
    apply select_traversals hu hw minimum ram many
      (data_from_clips ordJ col ret (fun j ↦ (cl j).2.2) (fun i ↦ (clipped i).2)) met ao bo
    · rintro _ _ ⟨i,edge⟩
      exact Or.inl (Or.inl ⟨row i,sub_arc (rh i).2.1 edge⟩)
    · rintro x ⟨i,hx⟩
      exact mid_in_band S i (support i x hx)

end GroupOptimization.OrderedReturns

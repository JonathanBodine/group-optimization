module

public import GroupOptimization.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

public section

namespace GroupOptimization.DirectedPaths

variable {V : Type*} {k : ℕ}

/-- Add one marker per desired path. A matching follows graph arcs, fixes idle
vertices, enters the graph at a start and leaves the graph at an end. -/
private def RouteStep (D : Digraph V) (S T : Finset V) :
    V ⊕ Fin k → V ⊕ Fin k → Prop
  | .inl x, .inl y => x = y ∨ D.Adj x y
  | .inl x, .inr _ => x ∈ T
  | .inr _, .inl y => y ∈ S
  | .inr _, .inr _ => False

private def orbit (f : V ⊕ Fin k → V ⊕ Fin k) (i : Fin k) : ℕ → V ⊕ Fin k
  | 0 => .inr i
  | n + 1 => f (orbit f i n)

private def Clear (f : V ⊕ Fin k → V ⊕ Fin k) (i : Fin k) (n : ℕ) : Prop :=
  ∀ m < n, ∀ j, orbit f i (m+1) ≠ .inr j

private theorem orbit_unique {f : V ⊕ Fin k → V ⊕ Fin k} (hf : Function.Injective f)
    {i j : Fin k} {a b : ℕ} (ha : Clear f i a) (hb : Clear f j b)
    (he : orbit f i a = orbit f j b) : i = j ∧ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨Sum.inr.inj he, rfl⟩
    | succ b => exact (hb b (by omega) i he.symm).elim
  | succ a ih =>
    cases b with
    | zero => exact (ha a (by omega) j he).elim
    | succ b =>
      obtain ⟨h, h'⟩ := ih (fun m hm => ha m (by omega)) (fun m hm => hb m (by omega)) (hf he)
      exact ⟨h, congrArg Nat.succ h'⟩

private theorem marker_returns [Fintype V] {f : V ⊕ Fin k → V ⊕ Fin k}
    (hf : Function.Injective f) (i : Fin k) : ∃ n, ∃ j, orbit f i (n+1) = .inr j := by
  by_contra! h
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (orbit f i)
  exact hab (orbit_unique hf (fun m _ => h m) (fun m _ => h m) he).2

private theorem matching_to_linkage [Fintype V] [DecidableEq V] (D : Digraph V) (S T : Finset V)
    (f : V ⊕ Fin k → V ⊕ Fin k) (hf : Function.Injective f)
    (hs : ∀ x, RouteStep D S T x (f x)) :
    ∃ U : Linkage D k, U.starts ⊆ S ∧ U.ends ⊆ T := by
  classical
  let len (i : Fin k) := Nat.find (marker_returns hf i)
  have clear (i) : Clear f i (len i) :=
    fun m hm j he => Nat.find_min (marker_returns hf i) hm ⟨j, he⟩
  have last (i) : ∃ j, orbit f i (len i + 1) = .inr j := Nat.find_spec (marker_returns hf i)
  have pos (i) : 0 < len i := by
    by_contra! h
    obtain ⟨j, hj⟩ := last i
    rw [show len i = 0 by omega] at hj
    change f (.inr i) = .inr j at hj
    have hh := hs (.inr i)
    rw [hj] at hh
    exact hh
  have orig (i) (p : Fin (len i)) : ∃ x, orbit f i (p.val+1) = .inl x := by
    cases h : orbit f i (p.val+1) with
    | inl x => exact ⟨x, rfl⟩
    | inr j => exact (clear i p.val p.isLt j h).elim
  choose v hv using orig
  have distinct {i j} {p : Fin (len i)} {q : Fin (len j)} (h : v i p = v j q) :
      i = j ∧ p.val = q.val := by
    have he := (hv i p).trans ((congrArg Sum.inl h).trans (hv j q).symm)
    obtain ⟨hij, hpq⟩ := orbit_unique hf (fun m hm => clear i m (by omega))
      (fun m hm => clear j m (by omega)) he
    exact ⟨hij, by omega⟩
  let P (i : Fin k) : DirPath D := {
    verts := List.ofFn (v i)
    nonempty := by simpa using (Nat.ne_of_gt (pos i))
    nodup := List.nodup_ofFn.mpr fun _ _ h => Fin.ext (distinct h).2
    chain := by
      apply List.isChain_ofFn.mpr
      intro p hp
      let a : Fin (len i) := ⟨p, by omega⟩
      let b : Fin (len i) := ⟨p+1, hp⟩
      have hstep := hs (orbit f i (p+1))
      change RouteStep D S T (orbit f i (p+1)) (orbit f i (p+1+1)) at hstep
      rw [hv i a, hv i b] at hstep
      exact hstep.resolve_left (fun he => Nat.ne_of_lt (Nat.lt_succ_self p) (distinct he).2) }
  let U : Linkage D k := {
    paths := P
    disjoint := by
      intro i j hij x hxi hxj
      obtain ⟨a, ha⟩ := List.mem_ofFn.mp hxi
      obtain ⟨b, hb⟩ := List.mem_ofFn.mp hxj
      exact hij (distinct (ha.trans hb.symm)).1 }
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    let p : Fin (len i) := ⟨0, pos i⟩
    have he : f (.inr i) = .inl (v i p) := hv i p
    have hstep := hs (.inr i)
    rw [he] at hstep
    change (List.ofFn (v i)).head _ ∈ S
    simpa [List.head_eq_getElem] using (show v i p ∈ S from hstep)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    let p : Fin (len i) := ⟨len i - 1, by have := pos i; omega⟩
    have hp : p.val + 1 = len i := by dsimp [p]; have := pos i; omega
    obtain ⟨j, hj⟩ := last i
    have hstep := hs (orbit f i (len i))
    change RouteStep D S T (orbit f i (len i)) (orbit f i (len i+1)) at hstep
    rw [hj, ← hp, hv i p] at hstep
    change (List.ofFn (v i)).getLast _ ∈ T
    simpa [List.getLast_eq_getElem, p] using (show v i p ∈ T from hstep)

/-- A failed Hall inequality gives the two sides of a vertex cut. The difference
between the incoming and outgoing sides consists of the deleted vertices. -/
theorem linkage_or_barrier [Fintype V] [DecidableEq V]
    (D : Digraph V) (S T : Finset V) (k : ℕ) :
    (∃ U : Linkage D k, U.starts ⊆ S ∧ U.ends ⊆ T) ∨
    ∃ A B : Finset V, S ⊆ B ∧ Disjoint A T ∧ A ⊆ B ∧
      (∀ x ∈ A, ∀ y, D.Adj x y → y ∈ B) ∧ (B \ A).card < k := by
  classical
  let N (x : V ⊕ Fin k) := Finset.univ.filter (RouteStep D S T x)
  by_cases hall : ∀ L : Finset (V ⊕ Fin k), L.card ≤ (L.biUnion N).card
  · obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact Or.inl (matching_to_linkage D S T f hinj (fun x => (Finset.mem_filter.mp (hf x)).2))
  push Not at hall
  obtain ⟨L, hL⟩ := hall
  let R := L.biUnion N
  have into {x y} (hx : x ∈ L) (h : RouteStep D S T x y) : y ∈ R :=
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hAB : L.toLeft ⊆ R.toLeft :=
    fun x hx => Finset.mem_toLeft.mpr (into (Finset.mem_toLeft.mp hx) (Or.inl rfl))
  have cardL := Finset.card_toLeft_add_card_toRight (u := L)
  have cardR := Finset.card_toLeft_add_card_toRight (u := R)
  change R.card < L.card at hL
  have hab := Finset.card_le_card hAB
  have haux : R.toRight.card < L.toRight.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < L.toRight.card)
  have hc : L.toRight.card ≤ k := by simpa using L.toRight.card_le_univ
  refine Or.inr ⟨L.toLeft, R.toLeft, ?_, ?_, hAB, ?_, ?_⟩
  · intro y hy
    exact Finset.mem_toLeft.mpr (into (Finset.mem_toRight.mp hi) hy)
  · apply Finset.disjoint_left.mpr
    intro x hx hxT
    have hallRight : (Finset.univ : Finset (Fin k)) ⊆ R.toRight :=
      fun j _ => Finset.mem_toRight.mpr (into (Finset.mem_toLeft.mp hx) hxT)
    have := Finset.card_le_card hallRight
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  · intro x hx y hxy
    exact Finset.mem_toLeft.mpr (into (Finset.mem_toLeft.mp hx) (Or.inr hxy))
  · rw [Finset.card_sdiff_of_subset hAB]
    omega

private theorem barrier_blocks {D : Digraph V} [DecidableEq V] {A B : Finset V}
    (harc : ∀ x ∈ A, ∀ y, D.Adj x y → y ∈ B) {s t : V} (hs : s ∈ B) (ht : t ∉ A) :
    ¬ WalkAvoiding D s t (B \ A) := by
  rintro ⟨W, rfl, rfl, hW⟩
  let l := W.verts
  have inside (n : ℕ) (hn : n < l.length) : l[n] ∈ A := by
    have toA (m : ℕ) (hm : m < l.length) (hB : l[m] ∈ B) : l[m] ∈ A :=
      by_contra fun h => hW _ (List.getElem_mem hm) (Finset.mem_sdiff.mpr ⟨hB, h⟩)
    induction n with
    | zero =>
      apply toA
      simpa [DirWalk.start, List.head_eq_getElem] using hs
    | succ n ih => exact toA _ _ (harc _ (ih (by omega)) _ (List.isChain_iff_getElem.mp W.chain n hn))
  apply ht
  have hp : 0 < l.length := List.length_pos_iff.mpr W.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using inside (l.length-1) (by omega)

/-- Directed set Menger, allowing shared terminals and singleton paths. -/
theorem setMenger [Fintype V] [DecidableEq V] (D : Digraph V) : SetMenger D := by
  classical
  intro S T k
  constructor
  · rintro ⟨U, hS, hT⟩ X hX
    have survivor : ∃ i, (U.paths i).toDirWalk.Avoids X := by
      by_contra! h
      have hit (i) : ∃ x, x ∈ (U.paths i).verts ∧ x ∈ X := by
        simpa [DirWalk.Avoids] using h i
      choose x hpath hmem using hit
      let pick (i : Fin k) : X := ⟨x i, hmem i⟩
      have bound := Fintype.card_le_of_injective pick (by
        intro i j h
        by_contra hij
        have h' : x i = x j := congrArg Subtype.val h
        exact U.disjoint hij (hpath i) (h' ▸ hpath j))
      simp only [Fintype.card_fin, Fintype.card_coe] at bound
      omega
    obtain ⟨i, hi⟩ := survivor
    exact ⟨_, hS (Finset.mem_image_of_mem _ (Finset.mem_univ i)), _,
      hT (Finset.mem_image_of_mem _ (Finset.mem_univ i)), (U.paths i).toDirWalk, rfl, rfl, hi⟩
  · intro survives
    rcases linkage_or_barrier D S T k with found | ⟨A, B, hS, hT, _, step, card⟩
    · exact found
    obtain ⟨s, hs, t, ht, hw⟩ := survives _ card
    exact (barrier_blocks step (hS hs) (Finset.disjoint_right.mp hT ht) hw).elim

/-- Remove repetitions without changing either endpoint or introducing vertices. -/
private theorem shortenChain {R : V → V → Prop} (l : List V) (a : V)
    (h : (a :: l).IsChain R) :
    ∃ q : List V, (a :: q).IsChain R ∧ (a :: q).Nodup ∧
      (a :: q).getLast? = (a :: l).getLast? ∧ (a :: q) ⊆ (a :: l) := by
  classical
  induction l generalizing a with
  | nil => exact ⟨[], h, by simp, rfl, fun _ hx => hx⟩
  | cons b l ih =>
    obtain ⟨q, hc, hn, he, hs⟩ := ih b (List.isChain_cons_cons.mp h).2
    by_cases ha : a ∈ b :: q
    · obtain ⟨p, r, hsplit⟩ := List.append_of_mem ha
      have hsuf : a :: r <:+ b :: q := ⟨p, hsplit.symm⟩
      refine ⟨r, hc.suffix hsuf, hn.sublist hsuf.sublist, ?_, ?_⟩
      · rw [List.getLast?_cons_cons, ← he, hsplit,
          List.getLast?_append_of_ne_nil p (List.cons_ne_nil _ _)]
      · exact fun x hx => List.mem_cons_of_mem _ (hs (hsuf.sublist.subset hx))
    · exact ⟨b :: q, List.isChain_cons_cons.mpr ⟨h.rel, hc⟩, List.nodup_cons.mpr ⟨ha, hn⟩,
        by simpa only [List.getLast?_cons_cons] using he,
        by intro x hx; rcases List.mem_cons.mp hx with rfl | hx
           · exact .head _
           · exact List.mem_cons_of_mem _ (hs hx)⟩

theorem walkAvoiding_simple {D : Digraph V} {s t : V} {X : Finset V}
    (hw : WalkAvoiding D s t X) :
    ∃ P : DirPath D, P.start = s ∧ P.finish = t ∧ P.toDirWalk.Avoids X := by
  obtain ⟨⟨l, hn, hc⟩, hs, ht, hx⟩ := hw
  cases l with
  | nil => exact (hn rfl).elim
  | cons a l =>
    obtain ⟨q, hq, hnd, he, hsub⟩ := shortenChain l a hc
    refine ⟨⟨⟨a :: q, by simp, hq⟩, hnd⟩, hs, ?_, fun v hv => hx v (hsub hv)⟩
    have he' := Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil a q)).symm.trans
      (he.trans (List.getLast?_eq_some_getLast hn)))
    exact he'.trans ht

private def interiorGraph (D : Digraph V) (s t : V) : Digraph V where
  Adj x y := D.Adj x y ∧ y ≠ s ∧ y ≠ t

private noncomputable def firstNeighbors [Fintype V] (D : Digraph V) (s t : V) : Finset V := by
  classical exact Finset.univ.filter fun v => D.Adj s v ∧ v ≠ s ∧ v ≠ t

private noncomputable def lastNeighbors [Fintype V] (D : Digraph V) (s t : V) : Finset V := by
  classical exact Finset.univ.filter fun v => D.Adj v t ∧ v ≠ s ∧ v ≠ t

private theorem walkAvoiding_interior [Fintype V] [DecidableEq V] (D : Digraph V)
    {s t : V} (hst : s ≠ t) (hno : ¬ D.Adj s t) (X : Finset V)
    (h : WalkAvoiding D s t ((X.erase s).erase t)) :
    ∃ u ∈ firstNeighbors D s t, ∃ v ∈ lastNeighbors D s t,
      WalkAvoiding (interiorGraph D s t) u v X := by
  classical
  obtain ⟨⟨⟨L, hne, hc⟩, hd⟩, hs, ht, hX⟩ := walkAvoiding_simple h
  cases L with
  | nil => exact (hne rfl).elim
  | cons a L =>
    change a = s at hs
    subst a
    cases L with
    | nil => exact (hst ht).elim
    | cons b L =>
      change (b :: L).getLast (by simp) = t at ht
      obtain ⟨l, he⟩ : ∃ l, b :: L = l ++ [t] :=
        List.getLast?_eq_some_iff.mp ((List.getLast?_eq_some_getLast (List.cons_ne_nil b L)).trans
          (congrArg some ht))
      have hc' : (s :: (l ++ [t])).IsChain D.Adj := he ▸ hc
      have hd' : (s :: (l ++ [t])).Nodup := he ▸ hd
      have hX' (x : V) (hx : x ∈ l) : x ∉ (X.erase s).erase t := by
        apply hX
        change x ∈ s :: b :: L
        rw [he]
        simp [hx]
      have hn : l ≠ [] := by
        rintro rfl
        exact hno hc'.rel
      have hint (x : V) (hx : x ∈ l) : x ≠ s ∧ x ≠ t := by
        obtain ⟨hns, hdt⟩ := List.nodup_cons.mp hd'
        refine ⟨fun hxs => hns (hxs ▸ List.mem_append_left [t] hx), ?_⟩
        exact (List.nodup_append.mp hdt).2.2 x hx t (by simp)
      have hch : l.IsChain D.Adj := ((List.isChain_cons.mp hc').2).left_of_append
      have hu : D.Adj s (l.head hn) := by
        cases l with
        | nil => contradiction
        | cons a l => exact hc'.rel
      have hv : D.Adj (l.getLast hn) t :=
        (List.isChain_cons.mp hc').2.rel_getLast_head_of_append hn (List.cons_ne_nil t [])
      refine ⟨l.head hn, ?_, l.getLast hn, ?_, ⟨l, hn, hch.imp_of_mem_imp
        (fun _ y _ hy hxy => ⟨hxy, hint y hy⟩)⟩, rfl, rfl, ?_⟩
      · simpa [firstNeighbors] using And.intro hu (hint _ (List.head_mem hn))
      · simpa [lastNeighbors] using And.intro hv (hint _ (List.getLast_mem hn))
      · intro x hx hxx
        exact hX' x hx (Finset.mem_erase.mpr ⟨(hint x hx).2,
          Finset.mem_erase.mpr ⟨(hint x hx).1, hxx⟩⟩)

private theorem frameTerminalPath [Fintype V] (D : Digraph V) {s t : V} (hst : s ≠ t)
    (P : DirPath (interiorGraph D s t))
    (hS : P.start ∈ firstNeighbors D s t) (hT : P.finish ∈ lastNeighbors D s t) :
    ∃ Q : DirPath D, Q.verts = s :: (P.verts ++ [t]) ∧ Q.start = s ∧ Q.finish = t := by
  classical
  have hs : D.Adj s P.start ∧ P.start ≠ s ∧ P.start ≠ t := by simpa [firstNeighbors] using hS
  have ht : D.Adj P.finish t ∧ P.finish ≠ s ∧ P.finish ≠ t := by simpa [lastNeighbors] using hT
  have interior (x : V) (hx : x ∈ P.verts) : x ≠ s ∧ x ≠ t :=
    P.chain.induction (fun y => y ≠ s ∧ y ≠ t) _ (fun {_ _} h _ => h.2) (fun _ => hs.2) x hx
  have cp : (s :: P.verts).IsChain D.Adj :=
    List.IsChain.cons_of_ne_nil P.nonempty (P.chain.imp (fun _ _ h => h.1)) hs.1
  have hc : ((s :: P.verts) ++ [t]).IsChain D.Adj := cp.append (List.isChain_singleton _) (by
    intro x hx y hy
    have he : (s :: P.verts).getLast? = some P.finish := by
      rw [List.getLast?_cons_of_ne_nil P.nonempty]
      exact List.getLast?_eq_some_getLast _
    have hx' : x = P.finish := by simpa [he, eq_comm] using hx
    have hy' : y = t := by simpa [eq_comm] using hy
    exact hx' ▸ hy' ▸ ht.1)
  have hd : (s :: (P.verts ++ [t])).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨P.nodup, by simp, ?_⟩⟩
    · simp only [List.mem_append, List.mem_singleton]
      exact fun h => h.elim (fun hx => (interior s hx).1 rfl) hst
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact (interior a ha).2
  refine ⟨⟨⟨(s :: P.verts) ++ [t], by simp, hc⟩, hd⟩, rfl, rfl, ?_⟩
  change ((s :: P.verts) ++ [t]).getLast _ = t
  simp

/-- Apply set Menger to the possible first and last internal vertices. Their
intersection accounts for paths with exactly one internal vertex. -/
theorem terminalMenger [Fintype V] [DecidableEq V] (D : Digraph V) : TerminalMenger D := by
  classical
  intro s t k hst hno _
  constructor
  · rintro ⟨P, _, he, hdis⟩ X hlt hs ht
    by_contra hfail
    have hit (i : Fin k) : ∃ x ∈ (P i).verts, x ∈ X := by
      by_contra! h
      exact hfail ⟨(P i).toDirWalk, (he i).1, (he i).2, h⟩
    choose f hp hf using hit
    have inj : Function.Injective (fun i => (⟨f i, hf i⟩ : X)) := by
      intro i j hij
      by_contra hne
      have eq : f i = f j := congrArg Subtype.val hij
      rcases hdis hne (f i) (hp i) (eq ▸ hp j) with h | h
      · exact hs (h ▸ hf i)
      · exact ht (h ▸ hf i)
    have hle := Fintype.card_le_of_injective _ inj
    exact (not_le_of_gt hlt) (by simpa using hle)
  · intro hall
    obtain ⟨U, hU, hV⟩ := (setMenger (interiorGraph D s t)
      (firstNeighbors D s t) (lastNeighbors D s t) k).2 (by
        intro X hx
        have hle : ((X.erase s).erase t).card ≤ X.card := Finset.card_erase_le.trans Finset.card_erase_le
        exact walkAvoiding_interior D hst hno X (hall _ (lt_of_le_of_lt hle hx)
          (fun hs => (Finset.notMem_erase s X) (Finset.mem_of_mem_erase hs))
          (Finset.notMem_erase _ _)))
    have framing (i : Fin k) := frameTerminalPath D hst (U.paths i)
      (hU (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      (hV (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    choose P hP he using framing
    refine ⟨P, ?_, he, ?_⟩
    · intro i j hij
      by_contra h
      have hv := congrArg DirWalk.verts (congrArg DirPath.toDirWalk hij)
      change (P i).verts = (P j).verts at hv
      rw [hP i, hP j] at hv
      have eq : (U.paths i).verts = (U.paths j).verts :=
        List.append_cancel_right (List.cons.inj hv).2
      have mem := List.head_mem (U.paths i).nonempty
      exact U.disjoint h mem (eq ▸ mem)
    · intro i j hij x hi hj
      rw [hP i] at hi
      rw [hP j] at hj
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi hj
      exact hi.elim Or.inl fun hi => hi.elim (fun hix =>
        hj.elim Or.inl (fun hj => hj.elim (fun hjx => (U.disjoint hij hix hjx).elim) Or.inr)) Or.inr

end GroupOptimization.DirectedPaths

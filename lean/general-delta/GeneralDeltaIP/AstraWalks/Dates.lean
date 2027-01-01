module

public import GroupOptimization.Elementary.Ramsey
public import GroupOptimization.Statements.FenceTraversals
public import GroupOptimization.Statements.LinkageWall
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-! # Homogeneous samples with an independent upper bound on the time cuts

Specialize the comparison argument of Paper II, MinimalLinkageWall and
Elementary.Contacts. We retain the actual paths used for terminal access.
We need only the monotonicity, separation, and suffix properties, and the
cut budget n may exceed the number of surviving horizontal paths.
-/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open DirectedPaths FenceClosure LinkageWall Elementary
open FenceTraversals (OrderedTraversals IsContactHullFamily at_arc arc_adj arcs_le pos pos_get lookup
  infix_offset unique_row ordered_pos start_pos finish_pos start_mem finish_mem Hits extremePositions
  slice_exact restrictL sortFn)
open OrderedReturns (IsClip RamseySize)
open scoped Classical

variable {V : Type} {D : Digraph V} {p r k w n z s : ℕ}

public structure Dates [Fintype V] [DecidableEq V] (P : Linkage D p) (Q : Linkage D r)
    (b : V ⊕ V → ℤ) (n : ℕ) : Prop where
  mono : ∀ i, ∀ {x y}, x ∈ (P.paths i).verts → y ∈ (P.paths i).verts →
    (P.paths i).verts.idxOf x ≤ (P.paths i).verts.idxOf y → residualTime b x ≤ residualTime b y
  same : ∀ {i j l x y}, x ∈ (P.paths i).verts → x ∈ (Q.paths j).verts →
    y ∈ (P.paths i).verts → y ∈ (Q.paths l).verts → residualTime b x = residualTime b y → j = l
  cut : ∀ t, (residualCut b t).card ≤ n
  stable : ∀ i t, (Q.paths i).toDirWalk.Avoids (residualCut b t) →
    ∀ ⦃x y⦄, x ∈ (Q.paths i).verts → y ∈ (Q.paths i).verts →
      (Q.paths i).verts.idxOf x ≤ (Q.paths i).verts.idxOf y →
      residualTime b x ≤ t → residualTime b y ≤ t

public structure Choice (Q : Linkage D r) (k w : ℕ) (A : Set V) where
  L : Linkage D k
  C : Linkage D w
  ordered : OrderedTraversals L C
  carriers : (∃ e : Fin k ↪ Fin r, ∀ i, L.paths i = Q.paths (e i)) ∨
    (∃ e : Fin w ↪ Fin r, ∀ i, (C.paths i).IsSubpath (Q.paths (e i)))
  covered : ∀ x, L.UsesVertex x ∨ C.UsesVertex x → x ∈ A


private theorem sampled [Fintype V] [DecidableEq V] {rows cols : ℕ} (hcols : 3 ≤ cols)
    (P : Linkage D p) (Q : Linkage D r) (b : V ⊕ V → ℤ) (hn : 1 ≤ n)
    (ord : Dates P Q b n)
    (contacts : CommonContacts P Q (2*rows) (comparisons (2*rows) cols 1 * (2*(2*rows)+1)*n)) :
    Nonempty (Sample P Q b rows cols) := by
  classical
  let z := 2*rows
  let N := comparisons z cols 1
  obtain ⟨_,ram⟩ := comparison z cols 1
  obtain ⟨I,J,hI,hJ,met⟩ := contacts
  let row := I.orderEmbOfFin hI
  let col := J.orderEmbOfFin rfl
  have hit (i : Fin z) (j : Fin J.card) := met _ (I.orderEmbOfFin_mem hI i)
    _ (J.orderEmbOfFin_mem rfl j)
  choose x xr xc using hit
  let d := residualTime b
  let cuts j := Finset.univ.biUnion (fun i : Fin z ↦ residualCut b (d (x i j)))
  let bad (j l : Fin J.card) := ¬ (Q.paths (col l)).toDirWalk.Avoids (cuts j)
  have small (j) : (Finset.univ.filter (bad j)).card ≤ z*n := by
    apply (bad_paths (restrictL Q col.toEmbedding) (cuts j)).trans
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ _ n (fun i _ ↦ ord.cut (d (x i j)))
  have enough : N*(2*(z*n)+1) ≤ (Finset.univ : Finset (Fin J.card)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    apply le_trans _ hJ
    rw [Nat.mul_assoc N (2*z+1) n,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 z n]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨B,_,hB,clean⟩ := independent bad _ N Finset.univ enough (fun j _ ↦ small j)
  let sel := B.orderEmbOfFin hB
  let times (i : Fin z) (j : Fin N) := d (x i (sel j))
  obtain ⟨pick,_,eq⟩ := ram (fun j l i k ↦ compare (times i j) (times k l))
  let f i (j : Fin cols) := times i (pick j)
  have hom : Homogeneous f := fun _ _ _ _ h h' i k ↦
    congrFun (congrFun ((eq _ _ h).trans (eq _ _ h').symm) i) k
  have inj (i) : Function.Injective (f i) := by
    intro j k same
    exact pick.injective (sel.injective (col.injective (ord.same (xr i _) (xc i _)
      (xr i _) (xc i _) same)))
  obtain ⟨perm,inc,eh,mono⟩ := orient f (by omega) (m := rows) (by rfl) inj hom
  let src := perm.toEmbedding.trans (pick.toEmbedding.trans sel.toEmbedding)
  refine ⟨{ row := inc.trans row.toEmbedding, col := src.trans col.toEmbedding,
            mark := fun i j ↦ x (inc i) (src j), onRow := fun i j ↦ xr _ _,
            onCol := fun i j ↦ xc _ _, sorted := mono,
            homogeneous := fun _ _ _ _ h h' i k ↦ eh _ _ _ _ h h' (inc i) (inc k), cuts := ?_ }⟩
  intro i j l ne
  apply ord.stable
  have miss := not_not.mp (clean (src l) (B.orderEmbOfFin_mem hB _) (src j)
    (B.orderEmbOfFin_mem hB _) (src.injective.ne ne.symm))
  intro v hv hc
  exact miss v hv (Finset.mem_biUnion.mpr ⟨inc i,Finset.mem_univ _,hc⟩)


section
variable [Fintype V] [DecidableEq V] {P : Linkage D p} {Q : Linkage D r} {b : V ⊕ V → ℤ}
variable (S : Sample P Q b (k*w) (colsNeeded k w))

private theorem disjoint_bands (ord : Dates P Q b n) {A : Set V}
    (pIn : ∀ x, P.UsesVertex x → x ∈ A) (qIn : ∀ x, Q.UsesVertex x → x ∈ A)
    (pick : Fin w ↪ Fin (k*w)) (sep : ∀ i j, i<j → high S (pick i) < low S (pick j)) :
    Nonempty (Choice Q k w A) := by
  let col : Fin k ↪ Fin (colsNeeded k w) := Fin.castLEEmb (by dsimp [colsNeeded]; omega)
  let rows := (Fin.revPerm.toEmbedding.trans pick).trans S.row
  let band i := (residualTime b) ⁻¹' Set.Icc (low S (pick i)) (high S (pick i))
  have clips (i : Fin w) : ∃ path, IsClip path (P.paths (S.row (pick i))) (band i) := by
    let j := firstCol k w
    exact clip_exists ⟨_,S.onRow (pick i) j,time_bounds S _ j⟩
      (mono_convex (fun _ _ hx hy le ↦ ord.mono _ hx hy le) _ _)
  choose path clip using clips
  let L := restrictL Q (col.trans S.col)
  let C := ofPieces P rows (fun i ↦ path i.rev) (fun i ↦ (clip i.rev).1)
  refine ⟨⟨L,C,⟨?_,?_⟩,Or.inl ⟨col.trans S.col,fun _ ↦ rfl⟩,?_⟩⟩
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


  rintro x (⟨j,m⟩|⟨i,m⟩)
  · exact qIn _ ⟨_,m⟩
  exact pIn _ ⟨_,(((clip i.rev).2 _).mp m).1⟩
private theorem common_band (ord : Dates P Q b n) {A : Set V}
    (pIn : ∀ x, P.UsesVertex x → x ∈ A) (qIn : ∀ x, Q.UsesVertex x → x ∈ A) (hk : 0<k)
    (pick : Fin k ↪ Fin (k*w)) (t : ℤ)
    (inside : ∀ i, t ∈ Set.Icc (low S (pick i)) (high S (pick i))) :
    Nonempty (Choice Q k w A) := by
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
  refine ⟨⟨L,C,⟨?_,?_⟩,Or.inr ⟨mid.trans S.col,fun i ↦ (clip i).1⟩,?_⟩⟩
  · intro j i
    exact ⟨_,S.onRow (pick j) (mid i),((clip i).2 _).mpr ⟨S.onCol _ _,between i j⟩⟩
  · intro j i i' lt
    apply precedes
    intro x y hx xi hy yi
    by_contra! rev
    have lower := ((clip i').2 _ |>.mp yi).2.1
    have upper := ((clip i).2 _ |>.mp xi).2.2
    have mono := ord.mono (rows j) hy hx rev
    have gap : right i < left i' := by
      change 3*i.val+2 < 3*i'.val+0
      omega
    have sep := column_order S pick t inside gap ref ref
    change time S (pick ref) (left i') + 1 ≤ _ at lower
    change residualTime b x ≤ time S (pick ref) (right i) at upper
    omega


  rintro x (⟨j,m⟩|⟨i,m⟩)
  · exact pIn _ ⟨_,m⟩
  exact qIn _ ⟨_,(((clip i).2 _).mp m).1⟩

end

public theorem choosePaths [Fintype V] [DecidableEq V] (k w : ℕ) (hk : 0 < k) (hw : 0 < w)
    {P : Linkage D p} {Q : Linkage D r} (b : V ⊕ V → ℤ) (hn : 1 ≤ n)
    (ord : Dates P Q b n) {A : Set V}
    (pIn : ∀ x, P.UsesVertex x → x ∈ A) (qIn : ∀ x, Q.UsesVertex x → x ∈ A)
    (contacts : CommonContacts P Q (2*(k*w))
      (comparisons (2*(k*w)) (3*w+k+3) 1 * (2*(2*(k*w))+1)*n)) :
    Nonempty (Choice Q k w A) := by
  obtain ⟨S⟩ := sampled (rows := k*w) (cols := colsNeeded k w)
    (by dsimp [colsNeeded]; omega) P Q b hn ord contacts
  rcases interval_choice hk hw (low S) (high S) (fun i ↦ (time_bounds S i (firstCol k w)).2) with
    ⟨pick,hs⟩ | ⟨pick,t,hs⟩
  · exact disjoint_bands S ord pIn qIn pick hs
  · exact common_band S ord pIn qIn hk pick t hs

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

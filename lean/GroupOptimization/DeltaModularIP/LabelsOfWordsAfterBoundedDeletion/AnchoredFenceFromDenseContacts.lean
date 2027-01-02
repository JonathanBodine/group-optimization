import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromDenseContactsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.FenceFromOrderedTraversalsExplicit
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SeparationOfContacts
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.StatesCrossingLevel
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.TimeAntisymmetry
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.TimesOnReferences

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

omit [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_least (D : DenseContacts H q d b₀ r₀ n k η) :
    ∃ θ : Node V → ℝ, LeastWeights D θ := by
  let enc : Node V → Bool × Option (State V)
    | .source => (false,none)
    | .sink => (true,none)
    | .minus x => (false,some x)
    | .plus x => (true,some x)
  have inj : Function.Injective enc := by
    intro x y
    cases x <;> cases y <;> simp [enc]
  let N := Fintype.card (Bool × Option (State V))
  let K : Finset ℝ := {-1,0,1}
  have price {x y w} (h : Residual D x y w) : w ∈ K := by
    obtain ⟨e,_,h⟩ := h
    rcases h with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;>
      cases e <;> simp only [Arc.cost,K,weight] <;> try split
    all_goals norm_num
  let T (x : Node V) := {c | ∃ W : Walk (Node V) ℝ, W.last = x ∧ Function.Injective W.vertex ∧
      (∀ i : Fin W.length, Residual D (W.vertex i.castSucc) (W.vertex i.succ) (W.edge i)) ∧
      c = ∑ i, W.edge i}
  let f (p : Σ l : Fin N, Fin l.val → K) := ∑ i, (p.2 i).val
  have least (x) : ∃ t, IsLeast (T x) t := by
    have fin : (T x).Finite := by
      apply (Set.finite_range f).subset
      rintro _ ⟨W,_,i,a,rfl⟩
      have lt : W.length < N := by
        simpa [N] using Fintype.card_le_of_injective _ (inj.comp i)
      exact ⟨⟨⟨_,lt⟩,fun j ↦ ⟨W.edge j,price (a j)⟩⟩,rfl⟩
    have ne : (T x).Nonempty :=
      ⟨_,⟨0,fun _ ↦ x,Fin.elim0⟩,rfl,fun _ _ _ ↦ (show ∀ i j : Fin 1, i = j by omega) _ _,
        fun i ↦ Fin.elim0 i,rfl⟩
    obtain ⟨y,hy,le⟩ := Set.exists_min_image _ id fin ne
    exact ⟨y,hy,fun _ h ↦ le _ h⟩
  choose θ h using least
  exact ⟨θ,fun x _ ↦ h x⟩

private lemma anchoredFenceFromDenseContacts_aux_factorial (m : ℕ) (hm : 20 ≤ m) :
    24*m^4+3 ≤ m.factorial := by
  induction m,hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have a : (m+1)^4 ≤ (2*m)^4 := Nat.pow_le_pow_left (by omega) _
    rw [Nat.factorial_succ]
    rw [mul_pow] at a
    have b := Nat.mul_le_mul (show 16 ≤ m+1 by omega) ih
    omega

private lemma anchoredFenceFromDenseContacts_aux_numbers (s : ℕ) (hs : 2 ≤ s) :
    let w := s + fenceW s + s
    let p := 2*(fenceK s*w)
    let l := 3*w + fenceK s + 3
    0 < fenceK s ∧ 0 < p ∧ p ≤ z s ∧
      Elementary.comparisons p l 1 ≤ h s ^ (2^z s) := by
  intro w p l
  let m := h s
  have km : fenceK s ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have wm : w ≤ m := le_trans (show w ≤ fenceW s + 2*s by unfold w; omega) (le_max_right _ _)
  have k20 : 20 ≤ fenceK s := by
    let t := (s+1)^2
    have t9 : 9 ≤ t := by unfold t; nlinarith
    have a := Nat.pow_le_pow_right (show 0 < t*(2*t+1)+1 by omega) (show 1 ≤ t by omega)
    rw [pow_one] at a
    change 20 ≤ 1 + t * (t*(2*t+1)+1)^t
    have b : 3 ≤ (t*(2*t+1)+1)^t := by nlinarith
    exact le_trans (by decide : 20 ≤ 1+9*3) (Nat.add_le_add_left (Nat.mul_le_mul t9 b) _)
  have hm := k20.trans km
  have wp : 2 ≤ w := by unfold w; omega
  have pp : 0 < p := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  let M := 2*p*p+1
  have bound : 3*M ≤ z s := by
    have a : p ≤ 2*m*m := by unfold p; rw [mul_assoc]; gcongr
    have b := Nat.mul_le_mul a a
    have big := anchoredFenceFromDenseContacts_aux_factorial m hm
    have c : m.factorial ≤ z s := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2*fenceK s by omega))
      (Nat.le_add_right _ _)
    unfold M
    nlinarith
  have lp : l ≤ M := by
    have a : w ≤ fenceK s*w := Nat.le_mul_of_pos_left _ (by omega)
    have b : fenceK s ≤ fenceK s*w := Nat.le_mul_of_pos_right _ (by omega)
    unfold l M p
    nlinarith
  have pm : p ≤ M := by unfold M; nlinarith
  have hM : M ≤ 2^M := Nat.lt_two_pow_self.le
  have c : (3^p)^p + 1 ≤ 2^M := by
    have a : (3^p)^p ≤ ((2^2)^p)^p := by gcongr; norm_num
    rw [← pow_mul (2:ℕ) 2 p,← pow_mul (2:ℕ) (2*p) p] at a
    unfold M
    rw [pow_succ]
    have : 0 < 2^(2*p*p) := by positivity
    omega
  have e : (3^p)^p * l + 1 ≤ 2^(2*M) := by
    rw [two_mul,pow_add]
    have a := Nat.mul_le_mul c (lp.trans hM)
    have : 0 < l := by unfold l; omega
    nlinarith
  have a : (3^p)^p+1 ≤ 2^(2^M) := c.trans (Nat.pow_le_pow_right (by decide) hM)
  refine ⟨by omega,pp,by omega,max_le (Nat.one_le_pow _ _ (by change 0 < m; omega)) ?_⟩
  unfold Elementary.pairs
  calc
    _ ≤ (2^(2^M))^(2^(2*M)) := by gcongr; exact Nat.one_le_pow _ _ (by decide)
    _ = 2^(2^(3*M)) := by rw [← pow_mul,← pow_add,show M+2*M = 3*M by omega]
    _ ≤ _ := by change _ ≤ m^(2^z s); gcongr <;> omega

section

open DirectedPaths
open private FenceTraversals.restrictL from GroupOptimization.Digraph.OrderedTraversalFence
open private LinkageWall.Sample LinkageWall.Sample.mk LinkageWall.Traversals
  LinkageWall.Traversals.mk LinkageWall.Traversals.L LinkageWall.Traversals.C LinkageWall.colsNeeded LinkageWall.firstCol
  LinkageWall.lastCol LinkageWall.time LinkageWall.low
  LinkageWall.high LinkageWall.time_bounds LinkageWall.column_order
  LinkageWall.tripleCol LinkageWall.clip_exists LinkageWall.mono_convex
  LinkageWall.cut_convex LinkageWall.ofPieces LinkageWall.MonotoneOnPath
  LinkageWall.precedes LinkageWall.Homogeneous LinkageWall.orient
  LinkageWall.interval_choice LinkageWall.Stable LinkageWall.independent
  LinkageWall.Sample.row LinkageWall.Sample.col LinkageWall.Sample.mark
  LinkageWall.Sample.onRow LinkageWall.Sample.onCol LinkageWall.Sample.sorted
  LinkageWall.Sample.homogeneous LinkageWall.Sample.cuts
  from GroupOptimization.EP.MinimalLinkageWall

section

variable {X : Type} [DecidableEq X] [Fintype X] {Γ : Digraph X} {r w p : ℕ}

variable {P : DirectedPaths.Linkage Γ p} {Q : DirectedPaths.Linkage Γ r} {b : X ⊕ X → ℤ}

variable (S : LinkageWall.Sample P Q b (k*w) (LinkageWall.colsNeeded k w))

omit [Fintype X] in
private theorem anchoredFenceFromDenseContacts_aux_disjoint (ord : ∀ i, LinkageWall.MonotoneOnPath (P.paths i) (residualTime b))
    (pick : Fin w ↪ Fin (k*w)) (sep : ∀ i j, i<j → LinkageWall.high S (pick i) < LinkageWall.low S (pick j)) :
    ∃ T : LinkageWall.Traversals Q k w, ∀ x,
      (LinkageWall.Traversals.L T).UsesVertex x ∨ (LinkageWall.Traversals.C T).UsesVertex x →
        P.UsesVertex x ∨ Q.UsesVertex x := by
  let col : Fin k ↪ Fin (LinkageWall.colsNeeded k w) := Fin.castLEEmb (by dsimp [LinkageWall.colsNeeded]; omega)
  let rows := (Fin.revPerm.toEmbedding.trans pick).trans (LinkageWall.Sample.row S)
  let band i := (residualTime b) ⁻¹' Set.Icc (LinkageWall.low S (pick i)) (LinkageWall.high S (pick i))
  have clips (i : Fin w) : ∃ path, OrderedReturns.IsClip path (P.paths ((LinkageWall.Sample.row S) (pick i))) (band i) := by
    let j := LinkageWall.firstCol k w
    exact LinkageWall.clip_exists ⟨_,(LinkageWall.Sample.onRow S) (pick i) j,LinkageWall.time_bounds S _ j⟩
      (LinkageWall.mono_convex (fun _ _ hx hy le ↦ ord _ hx hy le) _ _)
  choose path clip using clips
  let L := FenceTraversals.restrictL Q (col.trans (LinkageWall.Sample.col S))
  let C := LinkageWall.ofPieces P rows (fun i ↦ path i.rev) (fun i ↦ (clip i.rev).1)
  refine ⟨LinkageWall.Traversals.mk L C ⟨?_,?_⟩ (Or.inl ⟨col.trans (LinkageWall.Sample.col S),fun _ ↦ rfl⟩),?_⟩
  · intro j i
    exact ⟨_,(LinkageWall.Sample.onCol S) (pick i.rev) (col j),((clip i.rev).2 _).mpr
      ⟨(LinkageWall.Sample.onRow S) _ _,LinkageWall.time_bounds S _ _⟩⟩
  · intro j i i' lt
    apply LinkageWall.precedes
    intro x y hx xi hy yi
    by_contra! rev
    have diff : col j ≠ LinkageWall.lastCol k w := by
      intro eq
      have num := congrArg Fin.val eq
      change j.val = 3*w+k+3-1 at num
      omega
    have byY := ((clip i'.rev).2 _ |>.mp yi).2.2
    have atX := ((clip i.rev).2 _ |>.mp xi).2.1
    have upper := (LinkageWall.Sample.cuts S) (pick i'.rev) (col j) (LinkageWall.lastCol k w) diff hy hx rev byY
    exact (sep _ _ (Fin.rev_lt_rev.mpr lt)).not_ge (atX.trans upper)
  · rintro x (⟨i,hx⟩ | ⟨i,hx⟩)
    · exact Or.inr ⟨LinkageWall.Sample.col S (col i),hx⟩
    · exact Or.inl ⟨_,(clip i.rev).1.sublist.subset hx⟩

omit [Fintype X] in
private theorem anchoredFenceFromDenseContacts_aux_common (ord : ∀ i, LinkageWall.MonotoneOnPath (P.paths i) (residualTime b)) (hk : 0<k)
    (pick : Fin k ↪ Fin (k*w)) (t : ℤ)
    (inside : ∀ i, t ∈ Set.Icc (LinkageWall.low S (pick i)) (LinkageWall.high S (pick i))) :
    ∃ T : LinkageWall.Traversals Q k w, ∀ x,
      (LinkageWall.Traversals.L T).UsesVertex x ∨ (LinkageWall.Traversals.C T).UsesVertex x →
        P.UsesVertex x ∨ Q.UsesVertex x := by
  let ref : Fin k := ⟨0,hk⟩
  let left := LinkageWall.tripleCol k (w := w) 0
  let mid := LinkageWall.tripleCol k (w := w) 1
  let right := LinkageWall.tripleCol k (w := w) 2
  let lo (i : Fin w) := LinkageWall.time S (pick ref) (left i) + 1
  let hi (i : Fin w) := LinkageWall.time S (pick ref) (right i)
  let band i := (residualTime b) ⁻¹' Set.Icc (lo i) (hi i)
  have lm (i) : left i < mid i := by change 3*_+0 < 3*_+1; omega
  have mr (i) : mid i < right i := by change 3*_+1 < 3*_+2; omega
  have between (i j) : LinkageWall.time S (pick j) (mid i) ∈ Set.Icc (lo i) (hi i) :=
    ⟨LinkageWall.column_order S pick t inside (lm i) ref j, (LinkageWall.column_order S pick t inside (mr i) j ref).le⟩
  have clips (i : Fin w) : ∃ path, OrderedReturns.IsClip path (Q.paths ((LinkageWall.Sample.col S) (mid i))) (band i) := by
    apply LinkageWall.clip_exists ⟨_,(LinkageWall.Sample.onCol S) (pick ref) (mid i),between i ref⟩
    apply LinkageWall.cut_convex
    · simpa only [lo,Int.add_sub_cancel] using (LinkageWall.Sample.cuts S) (pick ref) (mid i) (left i) (lm i).ne'
    · exact (LinkageWall.Sample.cuts S) (pick ref) (mid i) (right i) (mr i).ne
  choose path clip using clips
  let rows := pick.trans (LinkageWall.Sample.row S)
  let L := FenceTraversals.restrictL P rows
  let C := LinkageWall.ofPieces Q (mid.trans (LinkageWall.Sample.col S)) path (fun i ↦ (clip i).1)
  refine ⟨LinkageWall.Traversals.mk L C ⟨?_,?_⟩ (Or.inr ⟨mid.trans (LinkageWall.Sample.col S),fun i ↦ (clip i).1⟩),?_⟩
  · intro j i
    exact ⟨_,(LinkageWall.Sample.onRow S) (pick j) (mid i),((clip i).2 _).mpr ⟨(LinkageWall.Sample.onCol S) _ _,between i j⟩⟩
  · intro j i i' lt
    apply LinkageWall.precedes
    intro x y hx xi hy yi
    by_contra! rev
    have lower := ((clip i').2 _ |>.mp yi).2.1
    have upper := ((clip i).2 _ |>.mp xi).2.2
    have mono := ord (rows j) hy hx rev
    have gap : right i < left i' := by
      change 3*i.val+2 < 3*i'.val+0
      omega
    have sep := LinkageWall.column_order S pick t inside gap ref ref
    change LinkageWall.time S (pick ref) (left i') + 1 ≤ _ at lower
    change residualTime b x ≤ LinkageWall.time S (pick ref) (right i) at upper
    omega
  · rintro x (⟨i,hx⟩ | ⟨i,hx⟩)
    · exact Or.inl ⟨rows i,hx⟩
    · exact Or.inr ⟨_,(clip i).1.sublist.subset hx⟩

end

/- Each marked contact supplies a level. Discard conflicting columns
before comparing the levels, so every retained column respects all the
cuts from the other columns. Homogeneity of the pairwise comparisons then
allows either family to supply the ordered traversals. In both cases we
keep track of the original paths to recover the anchors. -/

private lemma anchoredFenceFromDenseContacts_aux_ordered
    {X : Type} [Fintype X] [DecidableEq X] {Γ : Digraph X} {r w : ℕ}
    (P : DirectedPaths.Linkage Γ (2*(k*w))) (Q : DirectedPaths.Linkage Γ r)
    (d : X → ℤ) (hk : 0 < k) (hw : 0 < w)
    (cap : Elementary.comparisons (2*(k*w)) (LinkageWall.colsNeeded k w) 1 *
      (2*(2*(k*w)*n)+1) ≤ r)
    (mono : ∀ i, LinkageWall.MonotoneOnPath (P.paths i) d)
    (meet : ∀ i j, ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts)
    (sep : ∀ i j l x y, x ∈ (P.paths i).verts → x ∈ (Q.paths j).verts →
      y ∈ (P.paths i).verts → y ∈ (Q.paths l).verts → d x = d y → j = l)
    (small : ∀ t : ℤ, (Finset.univ.filter fun j ↦
      ¬ LinkageWall.Stable (Q.paths j) (fun x ↦ d x ≤ t)).card ≤ n) :
    ∃ T : LinkageWall.Traversals Q k w, ∀ x,
      (LinkageWall.Traversals.L T).UsesVertex x ∨ (LinkageWall.Traversals.C T).UsesVertex x →
        P.UsesVertex x ∨ Q.UsesVertex x := by
  let p := 2*(k*w)
  let m := LinkageWall.colsNeeded k w
  let N := Elementary.comparisons p m 1
  obtain ⟨_,ram⟩ := Elementary.comparison p m 1
  choose x xr xc using meet
  let bad := fun j ↦ Finset.univ.biUnion fun i ↦ Finset.univ.filter fun l ↦
    ¬ LinkageWall.Stable (Q.paths l) (fun y ↦ d y ≤ d (x i j))
  have bound (j) : (bad j).card ≤ p*n := by
    simpa [p] using Finset.card_biUnion_le_card_mul Finset.univ _ n (fun i _ ↦ small (d (x i j)))
  obtain ⟨B,_,hB,clean⟩ := Flow.IndependentSet.select bound N Finset.univ (by simpa using cap)
  let sel := B.orderEmbOfFin hB
  let times (i : Fin p) (j : Fin N) := d (x i (sel j))
  obtain ⟨pick,_,eq⟩ := ram (fun j l i k ↦ compare (times i j) (times k l))
  let f i (j : Fin m) := times i (pick j)
  have hom : LinkageWall.Homogeneous f := fun _ _ _ _ h h' i k ↦
    congrFun (congrFun ((eq _ _ h).trans (eq _ _ h').symm) i) k
  have inj (i) : Function.Injective (f i) := fun j l same ↦
    pick.injective (sel.injective (sep i _ _ _ _ (xr i _) (xc i _) (xr i _) (xc i _) same))
  obtain ⟨perm,inc,eh,sorted⟩ := LinkageWall.orient f
    (by dsimp [m,LinkageWall.colsNeeded]; omega) (m := k*w) le_rfl inj hom
  let src := perm.toEmbedding.trans (pick.toEmbedding.trans sel.toEmbedding)
  let b : X ⊕ X → ℤ := Sum.elim d d
  have cuts (i j l) (ne : j ≠ l) :
      LinkageWall.Stable (Q.paths (src j)) (fun y ↦ d y ≤ d (x (inc i) (src l))) := by
    by_contra h
    exact clean _ (B.orderEmbOfFin_mem hB _) _ (B.orderEmbOfFin_mem hB _)
      (src.injective.ne ne.symm) (Finset.mem_biUnion.mpr
        ⟨inc i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  let S : LinkageWall.Sample P Q b (k*w) m :=
    LinkageWall.Sample.mk inc src (fun i j ↦ x (inc i) (src j)) (fun _ _ ↦ xr _ _)
      (fun _ _ ↦ xc _ _) sorted (fun _ _ _ _ h h' i j ↦ eh _ _ _ _ h h' (inc i) (inc j)) cuts
  rcases LinkageWall.interval_choice hk hw (LinkageWall.low S) (LinkageWall.high S)
    (fun i ↦ (LinkageWall.time_bounds S i (LinkageWall.firstCol k w)).2) with
      ⟨a,ha⟩ | ⟨a,t,ha⟩
  · exact anchoredFenceFromDenseContacts_aux_disjoint S mono a ha
  · exact anchoredFenceFromDenseContacts_aux_common S mono hk a t ha

end

private lemma anchoredFenceFromDenseContacts_aux_sample {p m : ℕ}
    (hp : 0 < η) (hq : η ≤ 1) (h : 8*(p:ℝ)/η ≤ n)
    (C : Finset (Fin k)) (hc : (m:ℝ)*(8/η)^p < C.card)
    (hit : Fin k → Fin n → Prop)
    (many : ∀ j ∈ C, η*n/4 ≤ ((Finset.univ.filter (hit j)).card : ℝ)) :
    ∃ (a : Fin p ↪ Fin n) (b : Fin m ↪ Fin k),
      (∀ j, b j ∈ C) ∧ ∀ i j, hit (b j) (a i) := by
  have grow (l : ℕ) (hl : l ≤ p) : ∃ I : Finset (Fin n), I.card = l ∧
      ∃ B ⊆ C, (m:ℝ)*(8/η)^(p-l) < B.card ∧ ∀ j ∈ B, ∀ i ∈ I, hit j i := by
    induction l with
    | zero => exact ⟨∅,rfl,C,Finset.Subset.rfl,by simpa using hc,by simp⟩
    | succ l ih =>
      obtain ⟨I,hi,B,sub,sz,meets⟩ := ih (by omega)
      have lp : (l:ℝ) < p := by exact_mod_cast hl
      have th := (div_le_iff₀ hp).mp h
      have ln : (l:ℝ) < n := by nlinarith
      have card : Iᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl,Fintype.card_fin,hi]
        exact Nat.sub_pos_of_lt (by exact_mod_cast ln))
      have above (j) (hj : j ∈ B) : η*n/8 ≤ ((Iᶜ.bipartiteAbove hit j).card : ℝ) := by
        have d : Finset.univ.filter (hit j) ⊆ I ∪ Iᶜ.bipartiteAbove hit j := by
          intro i hi
          by_cases h : i ∈ I
          · exact Finset.mem_union_left _ h
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_compl.mpr h,(Finset.mem_filter.mp hi).2⟩)
        have e := (Finset.card_le_card d).trans (Finset.card_union_le _ _)
        rw [hi] at e
        have e' : ((Finset.univ.filter (hit j)).card : ℝ) ≤ l + ((Iᶜ.bipartiteAbove hit j).card : ℝ) :=
          by exact_mod_cast e
        linarith [many j (sub hj)]
      have step : ∃ i ∈ Iᶜ, (B.card:ℝ)*η/8 ≤ (B.bipartiteBelow hit i).card := by
        by_contra! no
        have t := Finset.card_nsmul_lt_card_nsmul_of_le_of_lt hit card above no
        rw [nsmul_eq_mul,nsmul_eq_mul] at t
        have le : ((Iᶜ).card:ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ Iᶜ :
          Iᶜ.card ≤ n)
        nlinarith [mul_le_mul_of_nonneg_right le (show 0 ≤ (B.card:ℝ)*η by positivity)]
      obtain ⟨i,off,good⟩ := step
      refine ⟨insert i I,by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp off),hi],
        B.bipartiteBelow hit i,(Finset.filter_subset _ _).trans sub,?_,?_⟩
      · rw [show p-l = p-(l+1)+1 by omega,pow_succ,← mul_assoc,← mul_div_assoc] at sz
        linarith [(div_lt_iff₀ hp).mp sz]
      · intro j hj a ha
        obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact he
        exact meets _ hj _ ha
  obtain ⟨I,hi,B,hb,size,ok⟩ := grow p le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at size
  obtain ⟨b,mem⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := B)
    (by rw [Fintype.card_fin]; exact_mod_cast size.le)
  exact ⟨(I.orderEmbOfFin hi).toEmbedding,b,fun j ↦ hb (mem (Set.mem_range_self j)),
    fun i j ↦ ok _ (mem (Set.mem_range_self j)) _ (I.orderEmbOfFin_mem hi i)⟩

private def anchoredFenceFromDenseContacts_aux_read (cl : Ψ.MateClosed) (b : Bool)
    (R : Path Ψ) : Path Ψ :=
  if b then R else
    ⟨(simultaneousRepresentatives_aux_reverse (simultaneousRepresentatives_aux_full R)).toWalk,
      ⟨by
        rintro _ ⟨i,rfl⟩
        rw [← cl.1]
        exact ⟨_,R.inside.1 (Set.mem_range_self i.rev),rfl⟩,
       fun i ↦ by
        change Ψ.arc (R.edge i.rev) (mate (R.vertex i.castSucc.rev)) (mate (R.vertex i.succ.rev))
        rw [Fin.rev_castSucc,Fin.rev_succ]
        exact (cl.2 _ _ _).mp (R.inside.2 i.rev)⟩,
      (simultaneousRepresentatives_aux_reverse (simultaneousRepresentatives_aux_full R)).simple⟩

omit [Fintype E] [Fintype V] in
private lemma anchoredFenceFromDenseContacts_aux_read_mem (cl : Ψ.MateClosed)
    (R : Path Ψ) (x : State V) :
    x ∈ (anchoredFenceFromDenseContacts_aux_read cl false R).states ↔ mate x ∈ R.states := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,(signsAlongTheDoubleCover_aux_mate _).symm⟩
  · rintro ⟨i,hi⟩
    refine ⟨i.rev,?_⟩
    change mate (R.vertex i.rev.rev) = x
    rw [Fin.rev_rev,hi,signsAlongTheDoubleCover_aux_mate]

omit [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_sites (cl : Ψ.MateClosed)
    (b : Bool) (R : Path Ψ) {x} (hx : x ∈ (anchoredFenceFromDenseContacts_aux_read cl b R).states) :
    x.1 ∈ R.vertices := by
  cases b
  · exact ⟨mate x,(anchoredFenceFromDenseContacts_aux_read_mem cl R x).mp hx,rfl⟩
  · exact ⟨x,hx,rfl⟩

private lemma anchoredFenceFromDenseContacts_aux_reads (D : DenseContacts H q d b₀ r₀ n k η)
    (b : Bool) : References D.A (fun j ↦ anchoredFenceFromDenseContacts_aux_read D.closed b (D.R j)) := by
  cases b
  · obtain ⟨free,dis,L,R,ends,hl,hr⟩ := D.references
    refine ⟨?_,?_,fun i ↦ simultaneousRepresentatives_aux_reverse (R i),
      fun i ↦ simultaneousRepresentatives_aux_reverse (L i),?_,
      simultaneousRepresentatives_aux_revCong hr,simultaneousRepresentatives_aux_revCong hl⟩
    · intro j x hx y hy eq
      exact Function.Involutive.injective (signsAlongTheDoubleCover_aux_mate (V := V))
        (free j ((anchoredFenceFromDenseContacts_aux_read_mem _ _ _).mp hx)
          ((anchoredFenceFromDenseContacts_aux_read_mem _ _ _).mp hy) eq)
    · intro i j ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact Set.disjoint_left.mp (dis ne) (anchoredFenceFromDenseContacts_aux_sites _ _ _ hx)
        (e ▸ anchoredFenceFromDenseContacts_aux_sites _ _ _ hy)
    · intro i
      obtain ⟨a,l,r,z⟩ := ends i
      refine ⟨?_,?_,?_,?_⟩
      · change ((R i).vertex (Fin.rev 0)).1 ∈ _
        rw [Fin.rev_zero]
        exact z
      · change mate ((R i).vertex (Fin.last _).rev) = mate ((D.R i).vertex (Fin.rev 0))
        rw [Fin.rev_last,Fin.rev_zero]
        exact congrArg mate r
      · change mate ((L i).vertex (Fin.rev 0)) = mate ((D.R i).vertex (Fin.last _).rev)
        rw [Fin.rev_zero,Fin.rev_last]
        exact congrArg mate l
      · change ((L i).vertex (Fin.last _).rev).1 ∈ _
        rw [Fin.rev_last]
        exact a
  · exact D.references

private def anchoredFenceFromDenseContacts_aux_zone (θ : Node V → ℝ) (b : Bool) :
    Set (State V) :=
  if b then {x | 0 < tMinus θ x ∧ 0 < tPlus θ x}
  else {x | tMinus θ x < 0 ∧ tPlus θ x < 0}

omit [Fintype V] in
private lemma anchoredFenceFromDenseContacts_aux_zone_free (θ : Node V → ℝ) (b : Bool) :
    MateFree (anchoredFenceFromDenseContacts_aux_zone θ b) := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy eq
  change x = y at eq
  subst y
  by_cases e : u = v
  · rw [e]
  have ne : u = -v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all
  have a : tMinus θ (x,u) = -tPlus θ (x,v) := by rw [ne]; exact timeAntisymmetry θ (x,v)
  cases b <;> simp [anchoredFenceFromDenseContacts_aux_zone] at hx hy <;> exfalso <;> linarith

omit [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_bad {ι : Type} [Fintype ι]
    (R : ι → Path Ψ) (dis : Pairwise fun i j ↦ DisjointOver (R i).states (R j).states)
    (Z : Set (State V)) :
    {j | ∃ x ∈ Z, x.1 ∈ (R j).vertices}.toFinset.card ≤ Z.ncard := by
  let B := {j | ∃ x ∈ Z, x.1 ∈ (R j).vertices}.toFinset
  choose f hf mem using fun j : B ↦ (show ∃ x ∈ Z, x.1 ∈ (R j).vertices from Set.mem_toFinset.mp j.property)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (dis (fun h ↦ ne (Subtype.ext h))) (mem i) (e.symm ▸ mem j)
  have le := Fintype.card_le_of_injective (fun i : B ↦ (⟨f i,hf i⟩ : Z))
    (fun _ _ e ↦ inj (congrArg Subtype.val e))
  rwa [Fintype.card_coe,Set.fintypeCard_eq_ncard] at le

set_option maxHeartbeats 800000 in
private lemma anchoredFenceFromDenseContacts_aux_clean (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) {m p : ℕ}
    (bound : 3*n + 4*⌈(m:ℝ)*(8/η)^p⌉₊ ≤ cDense (s₀ b₀ r₀) n η) :
    ∃ C : Finset (Fin k), 4*⌈(m:ℝ)*(8/η)^p⌉₊ < C.card ∧
      (∀ j ∈ C, Dense D.P η (D.R j)) ∧
      (∀ j ∈ C, ∀ x : State V, x.1 ∈ (D.R j).vertices → x ∉ Y D.Ψ θ 0 ∪ Y' D.Ψ θ 0) ∧
      ∀ j ∈ C, ∀ i, ∀ x ∈ (D.P i).states, x.1 ∈ (D.R j).vertices → tMinus θ x ≠ 0 := by
  let zero := fun i ↦ Finset.univ.filter fun j ↦ ∃ x ∈ (D.P i).states,
    x.1 ∈ (D.R j).vertices ∧ tMinus θ x = 0
  have one (i) : (zero i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj l hl
    obtain ⟨x,⟨u,rfl⟩,hx,tx⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨y,⟨v,rfl⟩,hy,ty⟩ := (Finset.mem_filter.mp hl).2
    by_contra ne
    have mono := (timesAlongLinkage D θ hθ).2 i
    rcases lt_trichotomy u v with a|rfl|a
    · linarith only [tx,ty,separationOfContacts D θ hθ i j l ne _ _ a hx hy,mono _ (Set.mem_range_self u)]
    · exact Set.disjoint_left.mp (D.references.2.1 ne) hx hy
    · linarith only [tx,ty,separationOfContacts D θ hθ i l j (Ne.symm ne) _ _ a hy hx,mono _ (Set.mem_range_self v)]
  let Z := Y D.Ψ θ 0 ∪ Y' D.Ψ θ 0
  let A := {j | ∃ x ∈ Z, x.1 ∈ (D.R j).vertices}.toFinset
  let B := Finset.univ.biUnion zero
  let C := {j | Dense D.P η (D.R j)}.toFinset \ (A ∪ B)
  have room : 4*⌈(m:ℝ)*(8/η)^p⌉₊ < C.card := by
    obtain ⟨y,y'⟩ := statesCrossingLevel D θ hθ 0
    have ha : A.card ≤ n+n := by
      have h := anchoredFenceFromDenseContacts_aux_bad D.R D.references.2.1 Z
      unfold A
      rw [← Set.ncard_eq_toFinset_card'] at h ⊢
      exact h.trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add y y'))
    have hb : B.card ≤ n := by
      simpa using Finset.card_biUnion_le_card_mul Finset.univ zero 1 (fun i _ ↦ one i)
    have many := D.many
    rw [Set.ncard_eq_toFinset_card'] at many
    have sub : {j | Dense D.P η (D.R j)}.toFinset.card ≤ C.card + (A ∪ B).card :=
      Finset.card_le_card_sdiff_add_card
    have hab := (Finset.card_union_le A B).trans (Nat.add_le_add ha hb)
    have room' := (bound.trans_lt many).trans_le (sub.trans (Nat.add_le_add_left
      (hab.trans (by omega : n+n+n ≤ 3*n)) _))
    rw [add_comm (3*n)] at room'
    exact Nat.lt_of_add_lt_add_right room'
  have off (j) (hj : j ∈ C) (x : State V) (hx : x.1 ∈ (D.R j).vertices) : x ∉ Z :=
    fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _
      (Set.mem_toFinset.mpr ⟨x,h,hx⟩))
  refine ⟨C,room,fun _ hj ↦ Set.mem_toFinset.mp (Finset.mem_sdiff.mp hj).1,off,?_⟩
  intro j hj i x hx h hz
  exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,h,hz⟩⟩))

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_quarter
    {P : Fin n → Path Ψ} {R : Path Ψ} (dense : Dense P η R)
    (Ht : Bool × Bool → Fin n → Prop)
    (chooseTag : ∀ i, ¬ DisjointOver (P i).states R.states → ∃ c, Ht c i) :
    ∃ c, η*n/4 ≤ ((Finset.univ.filter (Ht c)).card : ℝ) := by
  let sets := fun c ↦ Finset.univ.filter (Ht c)
  have sub : {i | ¬ DisjointOver (P i).states R.states}.toFinset ⊆
      Finset.univ.biUnion sets := by
    intro i hi
    obtain ⟨c,h⟩ := chooseTag i (Set.mem_toFinset.mp hi)
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  unfold Dense at dense
  rw [Set.ncard_eq_toFinset_card'] at dense
  by_contra! hn
  have le := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have lt : (∑ c, ((sets c).card : ℝ)) < ∑ _c : Bool × Bool, η*n/4 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hn i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    nsmul_eq_mul] at lt
  have q := dense.trans (Nat.cast_le.mpr le)
  rw [Nat.cast_sum] at q
  norm_num at lt
  linarith only [q,lt]

set_option maxHeartbeats 800000 in
private lemma anchoredFenceFromDenseContacts_aux_pick (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) {m p : ℕ} (hp : p ≤ z (s₀ b₀ r₀))
    (bound : 3*n + 4*⌈(m:ℝ)*(8/η)^p⌉₊ ≤ cDense (s₀ b₀ r₀) n η) :
    ∃ (b a : Bool) (I : Fin p ↪ Fin n) (J : Fin m ↪ Fin k),
      (∀ j (x : State V), x.1 ∈ (D.R (J j)).vertices → x ∉ Y D.Ψ θ 0 ∪ Y' D.Ψ θ 0) ∧
      ∀ i j, ∃ x ∈ (D.P (I i)).states, x ∈ (anchoredFenceFromDenseContacts_aux_read
        D.closed b (D.R (J j))).states ∧ x ∈ anchoredFenceFromDenseContacts_aux_zone θ a := by
  obtain ⟨C,room,density,off,zero⟩ := anchoredFenceFromDenseContacts_aux_clean D θ hθ bound
  let Ht := fun (c : Bool × Bool) j i ↦ ∃ x ∈ (D.P i).states,
    x ∈ (anchoredFenceFromDenseContacts_aux_read D.closed c.1 (D.R j)).states ∧
      x ∈ anchoredFenceFromDenseContacts_aux_zone θ c.2
  have chooseTag (j) (hj : j ∈ C) (i) (hi : ¬ DisjointOver (D.P i).states (D.R j).states) :
      ∃ c, Ht c j i := by
    obtain ⟨v,⟨x,hx,rfl⟩,h⟩ := Set.not_disjoint_iff.mp hi
    have nz := zero j hj i x hx h
    have sign : ∃ a, x ∈ anchoredFenceFromDenseContacts_aux_zone θ a := by
      have le := (timesAlongLinkage D θ hθ).2 i x hx
      rcases lt_or_gt_of_ne nz with lt|gt
      · have neg : tPlus θ x < 0 := lt_of_not_ge fun h' ↦ off j hj x h
          (Or.inr ⟨(D.P i).inside.1 hx,lt,h'⟩)
        exact ⟨false,lt,neg⟩
      · exact ⟨true,gt,gt.trans_le le⟩
    obtain ⟨a,ha⟩ := sign
    obtain ⟨y,hy,e⟩ := h
    rcases mateOrbits_aux_pair e with rfl|rfl
    · exact ⟨(true,a),_,hx,hy,ha⟩
    · exact ⟨(false,a),_,hx,(anchoredFenceFromDenseContacts_aux_read_mem _ _ _).mpr hy,ha⟩
  have tags (j) (hj : j ∈ C) := anchoredFenceFromDenseContacts_aux_quarter
    (density j hj) (fun c ↦ Ht c j) (chooseTag j hj)
  choose! tag den using tags
  obtain ⟨c,_,size⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ C) ↦ Finset.mem_univ (tag i))
    (show (Finset.univ : Finset (Bool × Bool)).card * ⌈(m:ℝ)*(8/η)^p⌉₊ < C.card by simpa using room)
  have ord : 8 * (p:ℝ) / η ≤ n := le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by norm_num)) D.density.1.le) D.order
  obtain ⟨I,J,sample,meets⟩ := anchoredFenceFromDenseContacts_aux_sample (m := m) D.density.1 D.density.2
    ord _ ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr size)) (Ht c)
      (fun j hj ↦ by
        obtain ⟨h,e⟩ := Finset.mem_filter.mp hj
        rw [← e]; exact den _ h)
  exact ⟨c.1,c.2,I,J,fun j ↦ off _ (Finset.mem_filter.mp (sample j)).1,meets⟩

section

open DirectedPaths
open private FenceTraversals.pos FenceTraversals.infix_offset FenceTraversals.pos_get
  FenceTraversals.start_mem FenceTraversals.finish_mem FenceTraversals.lookup
  from GroupOptimization.Digraph.OrderedTraversalFence

open private LinkageWall.Stable LinkageWall.ConvexOn LinkageWall.clip_exists
  LinkageWall.MonotoneOnPath LinkageWall.ofPieces LinkageWall.Traversals
  LinkageWall.colsNeeded LinkageWall.reserveCount LinkageWall.Traversals.L LinkageWall.Traversals.C
  from GroupOptimization.EP.MinimalLinkageWall

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_member (P : Path Ψ) {x} :
    x ∈ (anchoredFenceFromDenseContacts_aux_dir P).verts ↔ x ∈ P.states :=
  List.mem_ofFn

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_pos (P : Path Ψ) (i) :
    FenceTraversals.pos (anchoredFenceFromDenseContacts_aux_dir P) (P.vertex i) = i.val := by
  have h := List.get_idxOf (List.nodup_ofFn.mpr P.simple)
    ⟨i.val,by simpa using i.isLt⟩
  change (List.ofFn P.vertex).idxOf (P.vertex i) = _
  simpa only [List.get_eq_getElem,List.getElem_ofFn,Fin.eta] using h

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_step (P : Path Ψ) (Z : State V → Prop)
    (h : ∀ i : Fin P.length, Z (P.vertex i.castSucc) → Z (P.vertex i.succ)) :
    LinkageWall.Stable (anchoredFenceFromDenseContacts_aux_dir P) Z := by
  have mon : Monotone (fun i ↦ Z (P.vertex i)) := Fin.monotone_iff_le_succ.mpr h
  intro x y hx hy le
  obtain ⟨i,rfl⟩ := (anchoredFenceFromDenseContacts_aux_member _).mp hx
  obtain ⟨j,rfl⟩ := (anchoredFenceFromDenseContacts_aux_member _).mp hy
  rw [anchoredFenceFromDenseContacts_aux_pos,anchoredFenceFromDenseContacts_aux_pos] at le
  exact mon (show i ≤ j from le)

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_subpos {P Q : DirPath (linkingMarks_aux_graph Ψ)}
    (s : Q.IsSubpath P) {x y} (hx : x ∈ Q.verts) (hy : y ∈ Q.verts)
    (le : FenceTraversals.pos Q x ≤ FenceTraversals.pos Q y) :
    FenceTraversals.pos P x ≤ FenceTraversals.pos P y := by
  obtain ⟨_,e,_⟩ := FenceTraversals.infix_offset s
  rw [e _ hx,e _ hy]
  exact Nat.add_le_add_left le _

private lemma anchoredFenceFromDenseContacts_aux_horizontal
    (D : DenseContacts H q d b₀ r₀ n k η) (θ) (hθ : LeastWeights D θ) (a : Bool) (i) :
    let P := anchoredFenceFromDenseContacts_aux_dir (D.P i)
    LinkageWall.ConvexOn P (anchoredFenceFromDenseContacts_aux_zone θ a) ∧
      LinkageWall.MonotoneOnPath P (fun x ↦ ⌈tMinus θ x⌉) := by
  intro P
  have mono {x y} (hx : x ∈ P.verts) (hy : y ∈ P.verts)
      (le : FenceTraversals.pos P x ≤ FenceTraversals.pos P y) :
      tMinus θ x ≤ tMinus θ y ∧ tPlus θ x ≤ tPlus θ y := by
    obtain ⟨j,rfl⟩ := (anchoredFenceFromDenseContacts_aux_member _).mp hx
    obtain ⟨l,rfl⟩ := (anchoredFenceFromDenseContacts_aux_member _).mp hy
    unfold P at le
    rw [anchoredFenceFromDenseContacts_aux_pos,anchoredFenceFromDenseContacts_aux_pos] at le
    rcases (show j ≤ l from le).eq_or_lt with rfl|lt
    · exact ⟨le_rfl,le_rfl⟩
    have h := statesCrossingLevel_aux_order D θ hθ i j l lt
    have ord := (timesAlongLinkage D θ hθ).2 i
    exact ⟨(ord _ (Set.mem_range_self j)).trans h,h.trans (ord _ (Set.mem_range_self l))⟩
  refine ⟨?_,fun _ _ hx hy le ↦ Int.ceil_mono (mono hx hy le).1⟩
  intro x y z hx hy hz xy yz l r
  cases a
  · obtain ⟨m,p⟩ := mono hy hz yz
    exact ⟨m.trans_lt r.1,p.trans_lt r.2⟩
  · obtain ⟨m,p⟩ := mono hx hy xy
    exact ⟨l.1.trans_le m,l.2.trans_le p⟩

private lemma anchoredFenceFromDenseContacts_aux_vertical
    (D : DenseContacts H q d b₀ r₀ n k η) (θ) (hθ : LeastWeights D θ) (b : Bool) (j) :
    let R := anchoredFenceFromDenseContacts_aux_read D.closed b (D.R j)
    ∀ l : Fin R.length, tMinus θ (R.vertex l.succ) ≤ tPlus θ (R.vertex l.castSucc) := by
  cases b
  · intro R l
    apply timesOnReferences D θ hθ ((D.R j).edge l.rev)
    refine ⟨j,Or.inr ⟨l.rev,rfl,?_,?_⟩⟩
    · change _ = mate (mate ((D.R j).vertex l.succ.rev))
      rw [Fin.rev_succ,signsAlongTheDoubleCover_aux_mate]; rfl
    · change _ = mate (mate ((D.R j).vertex l.castSucc.rev))
      rw [Fin.rev_castSucc,signsAlongTheDoubleCover_aux_mate]; rfl
  · intro R l
    exact timesOnReferences D θ hθ (R.edge l) _ _ ⟨j,Or.inl ⟨l,rfl,rfl,rfl⟩⟩

private lemma anchoredFenceFromDenseContacts_aux_convex
    (D : DenseContacts H q d b₀ r₀ n k η) (θ) (hθ : LeastWeights D θ) (b a : Bool) (j)
    (off : ∀ x : State V, x.1 ∈ (D.R j).vertices → x ∉ Y D.Ψ θ 0 ∪ Y' D.Ψ θ 0) :
    LinkageWall.ConvexOn (anchoredFenceFromDenseContacts_aux_dir
      (anchoredFenceFromDenseContacts_aux_read D.closed b (D.R j)))
        (anchoredFenceFromDenseContacts_aux_zone θ a) := by
  let R := anchoredFenceFromDenseContacts_aux_read D.closed b (D.R j)
  have edge := anchoredFenceFromDenseContacts_aux_vertical D θ hθ b j
  have safe (i) := off (R.vertex i)
    (anchoredFenceFromDenseContacts_aux_sites D.closed b (D.R j) (Set.mem_range_self i))
  intro x y z hx hy hz xy yz l r
  cases a
  · refine anchoredFenceFromDenseContacts_aux_step R
      (fun v ↦ v ∈ anchoredFenceFromDenseContacts_aux_zone θ false) ?_ hx hy xy l
    intro i h
    have neg : tMinus θ (R.vertex i.succ) < 0 := (edge i).trans_lt h.2
    exact ⟨neg,lt_of_not_ge fun g ↦ safe i.succ
      (Or.inr ⟨R.inside.1 (Set.mem_range_self _),neg,g⟩)⟩
  · by_contra bad
    refine anchoredFenceFromDenseContacts_aux_step R
      (fun v ↦ v ∉ anchoredFenceFromDenseContacts_aux_zone θ true) ?_ hy hz yz bad r
    intro i g h
    have pos : 0 < tPlus θ (R.vertex i.castSucc) := h.1.trans_le (edge i)
    exact g ⟨lt_of_not_ge fun u ↦ safe i.castSucc
      (Or.inl ⟨R.inside.1 (Set.mem_range_self _),u,pos⟩),pos⟩

private lemma anchoredFenceFromDenseContacts_aux_separate
    (D : DenseContacts H q d b₀ r₀ n k η) (θ) (hθ : LeastWeights D θ)
    {i j l} {x y} (hx : x ∈ (D.P i).states) (hy : y ∈ (D.P i).states)
    (a : x.1 ∈ (D.R j).vertices) (b : y.1 ∈ (D.R l).vertices)
    (eq : ⌈tMinus θ x⌉ = ⌈tMinus θ y⌉) : j = l := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  by_contra ne
  have mono := (timesAlongLinkage D θ hθ).2 i
  rcases lt_trichotomy u v with e|rfl|e
  · have h := separationOfContacts D θ hθ i j l ne _ _ e a b
    have lt := Int.ceil_lt_add_one (tMinus θ ((D.P i).vertex u))
    rw [eq] at lt
    linarith [mono _ (Set.mem_range_self u),Int.le_ceil (tMinus θ ((D.P i).vertex v))]
  · exact Set.disjoint_left.mp (D.references.2.1 ne) a b
  · have h := separationOfContacts D θ hθ i l j (Ne.symm ne) _ _ e b a
    have lt := Int.ceil_lt_add_one (tMinus θ ((D.P i).vertex v))
    rw [← eq] at lt
    linarith [mono _ (Set.mem_range_self v),Int.le_ceil (tMinus θ ((D.P i).vertex u))]

private lemma anchoredFenceFromDenseContacts_aux_small
    (D : DenseContacts H q d b₀ r₀ n k η) (θ) (hθ : LeastWeights D θ) (b : Bool)
    {m : ℕ} (J : Fin m ↪ Fin k) (Q : DirectedPaths.Linkage (linkingMarks_aux_graph D.Ψ) m)
    (sub : ∀ j, (Q.paths j).IsSubpath (anchoredFenceFromDenseContacts_aux_dir
      (anchoredFenceFromDenseContacts_aux_read D.closed b (D.R (J j))))) (t : ℤ) :
    (Finset.univ.filter fun j ↦ ¬ LinkageWall.Stable (Q.paths j)
      (fun x ↦ ⌈tMinus θ x⌉ ≤ t)).card ≤ n := by
  let R := fun j ↦ anchoredFenceFromDenseContacts_aux_read D.closed b (D.R (J j))
  have dis : Pairwise fun i j ↦ DisjointOver (R i).states (R j).states :=
    fun _ _ ne ↦ (anchoredFenceFromDenseContacts_aux_reads D b).2.1 (J.injective.ne ne)
  refine le_trans ?_ ((anchoredFenceFromDenseContacts_aux_bad R dis (Y D.Ψ θ t)).trans
    (statesCrossingLevel D θ hθ t).1)
  apply Finset.card_le_card
  intro j hj
  apply Set.mem_toFinset.mpr
  change ∃ x ∈ Y D.Ψ θ t, x.1 ∈ (R j).vertices
  by_contra bad
  apply (Finset.mem_filter.mp hj).2
  have stable : LinkageWall.Stable (anchoredFenceFromDenseContacts_aux_dir (R j))
      (fun x ↦ ⌈tMinus θ x⌉ ≤ t) := by
    apply anchoredFenceFromDenseContacts_aux_step
    intro i h
    apply Int.ceil_le.mpr
    refine (anchoredFenceFromDenseContacts_aux_vertical D θ hθ b (J j) i).trans ?_
    exact le_of_not_gt fun lt ↦ bad ⟨_,⟨(R j).inside.1 (Set.mem_range_self i.castSucc),
      Int.ceil_le.mp h,lt⟩,_,Set.mem_range_self _,rfl⟩
  intro x y hx hy xy
  exact stable ((sub j).sublist.subset hx) ((sub j).sublist.subset hy)
    (anchoredFenceFromDenseContacts_aux_subpos (sub j) hx hy xy)

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_clip {p : ℕ}
    (P : Fin p → Path Ψ) (dis : Pairwise fun i j ↦ Disjoint (P i).states (P j).states)
    (Z : Set (State V)) (hit : ∀ i, ∃ x ∈ (P i).states, x ∈ Z)
    (conv : ∀ i, LinkageWall.ConvexOn (anchoredFenceFromDenseContacts_aux_dir (P i)) Z) :
    ∃ L : DirectedPaths.Linkage (linkingMarks_aux_graph Ψ) p,
      ∀ i, (L.paths i).IsSubpath (anchoredFenceFromDenseContacts_aux_dir (P i)) ∧
        ∀ x, x ∈ (L.paths i).verts ↔ x ∈ (P i).states ∧ x ∈ Z := by
  have h (i) : ∃ Q, OrderedReturns.IsClip Q (anchoredFenceFromDenseContacts_aux_dir (P i)) Z := by
    obtain ⟨x,hx,hz⟩ := hit i
    exact LinkageWall.clip_exists ⟨x,(anchoredFenceFromDenseContacts_aux_member _).mpr hx,hz⟩ (conv i)
  choose Q sub using h
  have mem (i x) : x ∈ (Q i).verts ↔ x ∈ (P i).states ∧ x ∈ Z :=
    ((sub i).2 x).trans (and_congr_left' (anchoredFenceFromDenseContacts_aux_member _))
  exact ⟨⟨Q,fun i j ne _ hx hy ↦ Set.disjoint_left.mp (dis ne)
    ((mem i _).mp hx).1 ((mem j _).mp hy).1⟩,fun i ↦ ⟨(sub i).1,mem i⟩⟩

private lemma anchoredFenceFromDenseContacts_aux_geometry
    (D : DenseContacts H q d b₀ r₀ n k η) {K w m : ℕ}
    (hk : 0 < K) (hw : 0 < w) (hp : 2*(K*w) ≤ z (s₀ b₀ r₀))
    (bound : 3*n + 4*⌈(m:ℝ)*(8/η)^(2*(K*w))⌉₊ ≤ cDense (s₀ b₀ r₀) n η)
    (cap : Elementary.comparisons (2*(K*w)) (LinkageWall.colsNeeded K w) 1 *
      (2*(2*(K*w)*n)+1) ≤ m) :
    ∃ (R : Fin m → Path D.Ψ) (Q : DirectedPaths.Linkage (linkingMarks_aux_graph D.Ψ) m)
      (T : LinkageWall.Traversals Q K w) (Z : Set (State V)),
      References D.A R ∧ (∀ i, (Q.paths i).IsSubpath (anchoredFenceFromDenseContacts_aux_dir (R i))) ∧
      MateFree Z ∧ Z ⊆ D.Ψ.states ∧ ∀ x,
        (LinkageWall.Traversals.L T).UsesVertex x ∨ (LinkageWall.Traversals.C T).UsesVertex x → x ∈ Z := by
  obtain ⟨θ,hθ⟩ := anchoredFenceFromDenseContacts_aux_least D
  obtain ⟨b,a,I,J,off,hits⟩ := anchoredFenceFromDenseContacts_aux_pick D θ hθ hp bound
  let R := fun i ↦ anchoredFenceFromDenseContacts_aux_read D.closed b (D.R (J i))
  let Z := anchoredFenceFromDenseContacts_aux_zone θ a
  let d := fun x ↦ ⌈tMinus θ x⌉
  have refs : References D.A R := by
    obtain ⟨free,sep,L,B,ends,l,r⟩ := anchoredFenceFromDenseContacts_aux_reads D b
    exact ⟨fun i ↦ free _,fun _ _ ne ↦ sep (J.injective.ne ne),fun i ↦ L (J i),
      fun i ↦ B (J i),fun i ↦ ends _,simultaneousRepresentatives_aux_cong l J.injective,
      simultaneousRepresentatives_aux_cong r J.injective⟩
  have pos : 0 < 2*(K*w) := by positivity
  have pm : 0 < m := by
    refine lt_of_lt_of_le (Nat.mul_pos ?_ (Nat.succ_pos _)) cap
    exact Nat.le_max_left 1 _
  have row (i) : ∃ x ∈ (D.P (I i)).states, x ∈ Z := by
    obtain ⟨x,h,_,g⟩ := hits i ⟨0,pm⟩
    exact ⟨_,h,g⟩
  have col (j) : ∃ x ∈ (R j).states, x ∈ Z := by
    obtain ⟨x,_,h,g⟩ := hits ⟨0,pos⟩ j
    exact ⟨_,h,g⟩
  obtain ⟨P,cp⟩ := anchoredFenceFromDenseContacts_aux_clip (D.P ∘ I)
    (fun _ _ ne ↦ D.lightest.1.2 (I.injective.ne ne)) Z row
    (fun i ↦ (anchoredFenceFromDenseContacts_aux_horizontal D θ hθ a (I i)).1)
  obtain ⟨Q,cq⟩ := anchoredFenceFromDenseContacts_aux_clip R
    (fun _ _ ne ↦ Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (refs.2.1 ne)
      ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩) Z col
    (fun j ↦ anchoredFenceFromDenseContacts_aux_convex D θ hθ b a _ (off j))
  have mono (i) : LinkageWall.MonotoneOnPath (P.paths i) d := by
    intro x y hx hy xy
    exact (anchoredFenceFromDenseContacts_aux_horizontal D θ hθ a (I i)).2
      ((cp i).1.sublist.subset hx) ((cp i).1.sublist.subset hy)
      (anchoredFenceFromDenseContacts_aux_subpos (cp i).1 hx hy xy)
  have meet (i j) : ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts := by
    obtain ⟨x,u,v,h⟩ := hits i j
    exact ⟨x,((cp i).2 _).mpr ⟨u,h⟩,((cq j).2 _).mpr ⟨v,h⟩⟩
  have sep (i j l x y) (h₁ : x ∈ (P.paths i).verts) (h₂ : x ∈ (Q.paths j).verts)
      (h₃ : y ∈ (P.paths i).verts) (h₄ : y ∈ (Q.paths l).verts) (he : d x = d y) : j = l :=
    J.injective (anchoredFenceFromDenseContacts_aux_separate D θ hθ
      (((cp i).2 _).mp h₁).1 (((cp i).2 _).mp h₃).1
      (anchoredFenceFromDenseContacts_aux_sites D.closed b _ (((cq j).2 _).mp h₂).1)
      (anchoredFenceFromDenseContacts_aux_sites D.closed b _ (((cq l).2 _).mp h₄).1) he)
  obtain ⟨T,ht⟩ := anchoredFenceFromDenseContacts_aux_ordered P Q d hk hw cap mono meet sep
    (anchoredFenceFromDenseContacts_aux_small D θ hθ b J Q (fun i ↦ (cq i).1))
  refine ⟨R,Q,T,Z ∩ D.Ψ.states,refs,fun i ↦ (cq i).1,
    (anchoredFenceFromDenseContacts_aux_zone_free θ a).mono Set.inter_subset_left,
    Set.inter_subset_right,fun x hx ↦ ?_⟩
  rcases ht x hx with ⟨i,h⟩ | ⟨j,h⟩
  · obtain ⟨u,g⟩ := ((cp i).2 _).mp h
    exact ⟨g,(D.P (I i)).inside.1 u⟩
  · obtain ⟨u,g⟩ := ((cq j).2 _).mp h
    exact ⟨g,(R j).inside.1 u⟩

open private FenceTraversals.ordered_pos from GroupOptimization.Digraph.OrderedTraversalFence

/- When lifting from the adjacency digraph, choose the edge from its two
states alone. Thus each contact lifts to the very same arcs on the row and
column, even in the presence of parallel edges. -/

private def anchoredFenceFromDenseContacts_aux_matches (P : Path Ψ)
    (L : DirPath (linkingMarks_aux_graph Ψ)) : Prop :=
  P.first = L.start ∧ P.last = L.finish ∧ List.ofFn P.vertex = L.verts ∧
  ∀ (i : Fin P.length) (a : ∃ e, Ψ.arc e (P.vertex i.castSucc) (P.vertex i.succ)), P.edge i = Classical.choose a

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_lift (L : DirPath (linkingMarks_aux_graph Ψ))
    (hs : ∀ x ∈ L.verts, x ∈ Ψ.states) :
    ∃ P : Path Ψ, anchoredFenceFromDenseContacts_aux_matches P L := by
  obtain ⟨W,hw,hf,hl,he⟩ := linkingMarks_aux_walk L.toDirWalk hs
  have hi : Function.Injective W.vertex := List.nodup_ofFn.mp (he.symm ▸ L.nodup)
  have a (i : Fin W.length) : ∃ e, Ψ.arc e (W.vertex i.castSucc) (W.vertex i.succ) :=
    ⟨_,hw.2 i⟩
  exact ⟨⟨⟨W.length,W.vertex,fun i ↦ Classical.choose (a i)⟩,
    ⟨hw.1,fun i ↦ Classical.choose_spec (a i)⟩,hi⟩,hf,hl,he,fun _ _ ↦ rfl⟩

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_on {P : Path Ψ}
    {L : DirPath (linkingMarks_aux_graph Ψ)} (h : anchoredFenceFromDenseContacts_aux_matches P L)
    {x} : x ∈ P.states ↔ x ∈ L.verts := by
  rw [← h.2.2.1,List.mem_ofFn]
  rfl

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_index {P : Path Ψ}
    {L : DirPath (linkingMarks_aux_graph Ψ)} (h : anchoredFenceFromDenseContacts_aux_matches P L)
    (i) : FenceTraversals.pos L (P.vertex i) = i.val := by
  unfold FenceTraversals.pos
  rw [← h.2.2.1]
  exact anchoredFenceFromDenseContacts_aux_pos P i

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_arc {P Q : Path Ψ}
    {L M : DirPath (linkingMarks_aux_graph Ψ)}
    (p : anchoredFenceFromDenseContacts_aux_matches P L)
    (q : anchoredFenceFromDenseContacts_aux_matches Q M)
    (sub : M.IsSubpath L) {e x y} (use : Q.Uses e x y) : P.Uses e x y := by
  obtain ⟨i,rfl,rfl,rfl⟩ := use
  have h (j) : Q.vertex j ∈ M.verts := (anchoredFenceFromDenseContacts_aux_on q).mp
    (Set.mem_range_self j)
  obtain ⟨d,off,_⟩ := FenceTraversals.infix_offset sub
  have indices (j) : ∃ l, P.vertex l = Q.vertex j ∧ l.val = d+j.val := by
    obtain ⟨l,hl⟩ := (anchoredFenceFromDenseContacts_aux_on p).mpr (sub.sublist.subset (h j))
    exact ⟨l,hl,by rw [← anchoredFenceFromDenseContacts_aux_index p,hl,off _ (h j),
      anchoredFenceFromDenseContacts_aux_index q]⟩
  obtain ⟨a,ha,ea⟩ := indices i.castSucc
  obtain ⟨b,hb,eb⟩ := indices i.succ
  let j : Fin P.length := ⟨a.val,by simp only [Fin.val_succ,Fin.val_castSucc] at ea eb; omega⟩
  have x : P.vertex j.castSucc = Q.vertex i.castSucc := ha
  have y : P.vertex j.succ = Q.vertex i.succ := by
    rw [show j.succ = b from Fin.ext (by simp [j,ea,eb,Nat.add_assoc])]
    exact hb
  have eq {a b c d : State V} (s : a = c) (t : b = d)
      (h : ∃ e, Ψ.arc e a b) (g : ∃ e, Ψ.arc e c d) : Classical.choose h = Classical.choose g := by
    subst c d
    rfl
  exact ⟨j,(p.2.2.2 j ⟨_,P.inside.2 j⟩).trans
    ((eq x y _ _).trans (q.2.2.2 i ⟨_,Q.inside.2 i⟩).symm),x,y⟩

open FenceClosure

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_before {P Q R : Path Ψ}
    {L M N I J : DirPath (linkingMarks_aux_graph Ψ)}
    (p : anchoredFenceFromDenseContacts_aux_matches P L)
    (q : anchoredFenceFromDenseContacts_aux_matches Q M)
    (r : anchoredFenceFromDenseContacts_aux_matches R N)
    (ai : ∀ x, x ∈ L.verts → x ∈ M.verts → x ∈ I.verts)
    (aj : ∀ x, x ∈ L.verts → x ∈ N.verts → x ∈ J.verts)
    (ord : PrecedesOn L I J) : P.Before Q.states R.states := by
  intro i j hi hj
  have h (a) : P.vertex a ∈ L.verts :=
    (anchoredFenceFromDenseContacts_aux_on p).mp (Set.mem_range_self a)
  have lt := FenceTraversals.ordered_pos ord (h i) (h j)
    (ai _ (h i) ((anchoredFenceFromDenseContacts_aux_on q).mp hi))
    (aj _ (h j) ((anchoredFenceFromDenseContacts_aux_on r).mp hj))
  rw [anchoredFenceFromDenseContacts_aux_index p,anchoredFenceFromDenseContacts_aux_index p] at lt
  exact lt

private lemma anchoredFenceFromDenseContacts_aux_convert {s : ℕ} {Z : Set (State V)}
    (F : AlternatingFence (linkingMarks_aux_graph Ψ) (2*s) s)
    (hz : MateFree Z) (sub : Z ⊆ Ψ.states) (onZ : ∀ x, F.UsesVertex x → x ∈ Z)
    (ha : 0 < a) (hb : 0 < b) (ra : a ≤ s) (cb : b ≤ s) :
    ∃ G : Fence Ψ a b, G.MateFree ∧ ∀ i,
      (G.col i).first = (F.cols.paths (Fin.castLE cb i)).start ∧
      (G.col i).last = (F.cols.paths (Fin.castLE cb i)).finish := by
  let u := Fin.castLEEmb (Nat.mul_le_mul_left 2 ra)
  let v := Fin.castLEEmb cb
  choose R hr using fun i ↦ anchoredFenceFromDenseContacts_aux_lift (F.rows.paths (u i))
    (fun x hx ↦ sub (onZ x (.inl ⟨_,hx⟩)))
  choose C hc using fun j ↦ anchoredFenceFromDenseContacts_aux_lift (F.cols.paths (v j))
    (fun x hx ↦ sub (onZ x (.inr ⟨_,hx⟩)))
  have cross (i j) : Crossing (R i) (C j) := by
    have r := (F.onRow (u i) (v j)).sublist.subset
    have c := (F.onCol (u i) (v j)).sublist.subset
    obtain ⟨P,hp⟩ := anchoredFenceFromDenseContacts_aux_lift (F.contact (u i) (v j))
      (fun x hx ↦ sub (onZ x (.inl ⟨_,r hx⟩)))
    refine ⟨P,?_,fun _ _ _ h ↦
      ⟨anchoredFenceFromDenseContacts_aux_arc (hr i) hp (F.onRow _ _) h,
       anchoredFenceFromDenseContacts_aux_arc (hc j) hp (F.onCol _ _) h⟩⟩
    ext x
    rw [Set.mem_inter_iff,anchoredFenceFromDenseContacts_aux_on hp,
      anchoredFenceFromDenseContacts_aux_on (hr i),anchoredFenceFromDenseContacts_aux_on (hc j)]
    exact ⟨fun h ↦ ⟨r h,c h⟩,fun h ↦ F.allCommon _ _ _ h.1 h.2⟩
  refine ⟨⟨⟨ha,hb⟩,R,C,?_,?_,cross,?_,?_⟩,?_,fun i ↦ ⟨(hc i).1,(hc i).2.1⟩⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ F.rows.disjoint (u.injective.ne ne)
      ((anchoredFenceFromDenseContacts_aux_on (hr i)).mp hi)
      ((anchoredFenceFromDenseContacts_aux_on (hr j)).mp hj)
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ F.cols.disjoint (v.injective.ne ne)
      ((anchoredFenceFromDenseContacts_aux_on (hc i)).mp hi)
      ((anchoredFenceFromDenseContacts_aux_on (hc j)).mp hj)
  · intro j i k lt
    exact anchoredFenceFromDenseContacts_aux_before (hc j) (hr i) (hr k)
      (fun x h g ↦ F.allCommon _ _ x g h) (fun x h g ↦ F.allCommon _ _ x g h)
      (F.colOrder _ (u i) (u k) lt)
  · intro i j k lt
    have ord := F.rowOrder (u i) (v j) (v k) lt
    change (if i.val % 2 = 0 then _ else _) at ord
    simp only [Nat.even_iff]
    split <;> rename_i e
    · rw [ite_eq_left e] at ord
      exact anchoredFenceFromDenseContacts_aux_before (hr i) (hc j) (hc k)
        (F.allCommon _ _) (F.allCommon _ _) ord
    · rw [ite_eq_right e] at ord
      exact anchoredFenceFromDenseContacts_aux_before (hr i) (hc k) (hc j)
        (F.allCommon _ _) (F.allCommon _ _) ord
  · apply hz.mono
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact onZ x (.inl ⟨_,(anchoredFenceFromDenseContacts_aux_on (hr i)).mp hi⟩)
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact onZ x (.inr ⟨_,(anchoredFenceFromDenseContacts_aux_on (hc j)).mp hj⟩)

private lemma anchoredFenceFromDenseContacts_aux_budget {N p s : ℕ}
    (pos : 0 < p) (hp : p ≤ z s) (le : N ≤ h s ^ (2^z s))
    (n : ℕ) (hη : 0 < η) (u : η ≤ 1) :
    3*n + 4*⌈((N * (2*(p*n)+1) : ℕ):ℝ)*(8/η)^p⌉₊ ≤ cDense s n η := by
  let m₁ := h s ^ (2 ^ z s)
  let m₂ := m₁ * (z s + 1) * (m₁ * z s * 3^(z s))^(z s)
  have one : 0 < h s := lt_of_lt_of_le (by decide : 0 < 2)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hm : 0 < m₁ := pow_pos one _
  have hz := pos.trans_le hp
  have big : N*p ≤ m₂ := (Nat.mul_le_mul le (hp.trans (Nat.le_succ _))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (Nat.mul_pos hm hz) (by positivity)) _))
  have total : N * (2*(p*n)+1) ≤ m₁ + z s + 2*n*m₂ + 1 := by
    rw [show N * (2*(p*n)+1) = N + 2*n*(N*p) by ring]
    exact le_trans (Nat.add_le_add (le.trans (Nat.le_add_right _ _))
      (Nat.mul_le_mul_left _ big)) (Nat.le_succ _)
  have lb : (1:ℝ) ≤ 8/η := (le_div_iff₀ hη).mpr (by linarith only [u])
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 3 ≤ 5))
    (Nat.mul_le_mul_left 4 (Nat.ceil_mono (mul_le_mul (Nat.cast_le.mpr total)
      (pow_le_pow_right₀ lb hp) (by positivity) (by positivity))))

open private LinkageWall.Traversals.ordered LinkageWall.Traversals.carriers
  LinkageWall.middle_ordered LinkageWall.early LinkageWall.late LinkageWall.center
  LinkageWall.hull_iff LinkageWall.choose_indices LinkageWall.starts_inj LinkageWall.ends_inj
  LinkageWall.start_first LinkageWall.end_last from GroupOptimization.EP.MinimalLinkageWall

open private FenceTraversals.restrictL from GroupOptimization.Digraph.OrderedTraversalFence

/-- The two reserved blocks give distinct references for the two sets of ports. -/
private lemma anchoredFenceFromDenseContacts_aux_ports {X : Type} [DecidableEq X]
    {Γ : Digraph X} {m w : ℕ} {Q : DirectedPaths.Linkage Γ m}
    (T : LinkageWall.Traversals Q k (LinkageWall.reserveCount n w))
    (H : DirectedPaths.Linkage Γ k)
    (hull : FenceTraversals.IsContactHullFamily (LinkageWall.Traversals.L T)
      (FenceTraversals.restrictL (LinkageWall.Traversals.C T)
        (LinkageWall.center n w).toEmbedding) H)
    (be te : Fin n ↪ Fin k) :
    let L := LinkageWall.Traversals.L T
    let B := fun i ↦ (H.paths (be i)).finish
    let A := fun i ↦ (H.paths (te i)).start
    ∃ (f g : Fin n ↪ Fin m) (u v : Fin n → X), ∀ i,
      (u i ∈ (Q.paths (f i)).verts ∧ B i ∈ (L.paths (be i)).verts ∧
        u i ∈ (L.paths (be i)).verts ∧
        FenceTraversals.pos (L.paths (be i)) (B i) ≤ FenceTraversals.pos (L.paths (be i)) (u i)) ∧
      (v i ∈ (Q.paths (g i)).verts ∧ v i ∈ (L.paths (te i)).verts ∧
        A i ∈ (L.paths (te i)).verts ∧
        FenceTraversals.pos (L.paths (te i)) (v i) ≤ FenceTraversals.pos (L.paths (te i)) (A i)) := by
  intro L B A
  have onB (i) : B i ∈ (L.paths (be i)).verts :=
    (hull (be i)).1.sublist.subset (FenceTraversals.finish_mem _)
  have onA (i) : A i ∈ (L.paths (te i)).verts :=
    (hull (te i)).1.sublist.subset (FenceTraversals.start_mem _)
  rcases LinkageWall.Traversals.carriers T with ⟨e,actual⟩ | ⟨e,sub⟩
  · have BQ (i) : B i ∈ (Q.paths (e (be i))).verts := actual _ ▸ onB i
    have AQ (i) : A i ∈ (Q.paths (e (te i))).verts := actual _ ▸ onA i
    exact ⟨be.trans e,te.trans e,B,A,fun i ↦
      ⟨⟨BQ i,onB i,onB i,le_rfl⟩,⟨AQ i,onA i,onA i,le_rfl⟩⟩⟩
  · have ord := LinkageWall.Traversals.ordered T
    choose u ul uc using fun i ↦ ord.1 (be i) (LinkageWall.late n w i)
    choose v vl vc using fun i ↦ ord.1 (te i) (LinkageWall.early n w i)
    refine ⟨(LinkageWall.late n w).trans e,(LinkageWall.early n w).trans e,u,v,fun i ↦
      ⟨⟨(sub _).sublist.subset (uc i),onB i,ul i,?_⟩,
       ⟨(sub _).sublist.subset (vc i),vl i,onA i,?_⟩⟩⟩
    · have hit := (hull (be i)).2 _ |>.mp (FenceTraversals.finish_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (LinkageWall.hull_iff.mp hit).2.2
      have before : LinkageWall.center n w j < LinkageWall.late n w i := by
        change n+j.val < n+w+i.val
        omega
      exact le.trans (FenceTraversals.ordered_pos (ord.2 (be i) _ _ before) hx (ul i) hj (uc i)).le
    · have hit := (hull (te i)).2 _ |>.mp (FenceTraversals.start_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (LinkageWall.hull_iff.mp hit).2.1
      have before : LinkageWall.early n w i < LinkageWall.center n w j := by
        change i.val < n+j.val
        omega
      exact (FenceTraversals.ordered_pos (ord.2 (te i) _ _ before) (vl i) hx (vc i) hj).le.trans le

open private OuterReturns.walk_segment OuterReturns.walk_trans from GroupOptimization.EP.OuterThirdsFence

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_segment
    (P : DirPath (linkingMarks_aux_graph Ψ)) {x y : State V} {X : Finset (State V)}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts)
    (ord : FenceTraversals.pos P x ≤ FenceTraversals.pos P y) (avoids : P.toDirWalk.Avoids X) :
    WalkAvoiding (linkingMarks_aux_graph (cover H)) x y X := by
  obtain ⟨W,hx,hy,h⟩ := OuterReturns.walk_segment P hx hy ord avoids
  exact ⟨⟨W.verts,W.nonempty,W.chain.imp (fun _ _ ⟨e,g⟩ ↦ ⟨e,(Ψ.valid g).2.2⟩)⟩,hx,hy,h⟩

omit [Fintype E] in
private lemma anchoredFenceFromDenseContacts_aux_simple {x y : State V} (S : Set (State V))
    (h : ∀ X : Finset (State V), (∀ z ∈ S, z ∉ X) →
      WalkAvoiding (linkingMarks_aux_graph (cover H)) x y X) :
    ∃ P : Path (cover H), P.first = x ∧ P.last = y ∧ P.states ⊆ S := by
  obtain ⟨L,hx,hy,hl⟩ := walkAvoiding_simple (h Sᶜ.toFinset
    (fun _ hz hn ↦ Set.mem_toFinset.mp hn hz))
  obtain ⟨P,a,b,c⟩ := linkingMarks_aux_path L (fun _ _ ↦ Set.mem_univ _)
  exact ⟨P,a.trans hx,b.trans hy,fun z hz ↦ Classical.byContradiction fun hn ↦
    hl z ((c z).mp hz) (Set.mem_toFinset.mpr hn)⟩

private lemma anchoredFenceFromDenseContacts_aux_head (P : Path (cover H)) (R : Path Ψ)
    (L : DirPath (linkingMarks_aux_graph Ψ)) {x y : State V} (link : P.last = R.first)
    (mem : x ∈ (anchoredFenceFromDenseContacts_aux_dir R).verts)
    (hx : x ∈ L.verts) (hy : y ∈ L.verts) (ord : FenceTraversals.pos L x ≤ FenceTraversals.pos L y) :
    ∃ U : Path (cover H), U.first = P.first ∧ U.last = y ∧
      U.states ⊆ P.states ∪ R.states ∪ {z | z ∈ L.verts} := by
  apply anchoredFenceFromDenseContacts_aux_simple
  intro X off
  let Q := anchoredFenceFromDenseContacts_aux_dir R
  have head : WalkAvoiding (linkingMarks_aux_graph (cover H)) P.first Q.start X := by
    exact ⟨(anchoredFenceFromDenseContacts_aux_dir P).toDirWalk,List.head_ofFn (by simp),
      (List.getLast_ofFn (by simp)).trans (link.trans (List.head_ofFn (by simp)).symm),
      fun z hz ↦ off z (.inl (.inl ((anchoredFenceFromDenseContacts_aux_member P).mp hz)))⟩
  exact OuterReturns.walk_trans head (OuterReturns.walk_trans
    (anchoredFenceFromDenseContacts_aux_segment Q (FenceTraversals.start_mem _) mem
      (LinkageWall.start_first ..) (fun z hz ↦
        off z (.inl (.inr ((anchoredFenceFromDenseContacts_aux_member R).mp hz)))))
    (anchoredFenceFromDenseContacts_aux_segment L hx hy ord (fun z hz ↦ off z (.inr hz))))

private lemma anchoredFenceFromDenseContacts_aux_tail (P : Path (cover H)) (R : Path Ψ)
    (L : DirPath (linkingMarks_aux_graph Ψ)) {x y : State V} (link : P.first = R.last)
    (mem : y ∈ (anchoredFenceFromDenseContacts_aux_dir R).verts)
    (hx : x ∈ L.verts) (hy : y ∈ L.verts) (ord : FenceTraversals.pos L x ≤ FenceTraversals.pos L y) :
    ∃ U : Path (cover H), U.first = x ∧ U.last = P.last ∧
      U.states ⊆ P.states ∪ R.states ∪ {z | z ∈ L.verts} := by
  apply anchoredFenceFromDenseContacts_aux_simple
  intro X off
  let Q := anchoredFenceFromDenseContacts_aux_dir R
  have tail : WalkAvoiding (linkingMarks_aux_graph (cover H)) Q.finish P.last X := by
    exact ⟨(anchoredFenceFromDenseContacts_aux_dir P).toDirWalk,
      (List.head_ofFn (by simp)).trans (link.trans (List.getLast_ofFn (by simp)).symm),
      List.getLast_ofFn (by simp),
      fun z hz ↦ off z (.inl (.inl ((anchoredFenceFromDenseContacts_aux_member P).mp hz)))⟩
  exact OuterReturns.walk_trans
    (anchoredFenceFromDenseContacts_aux_segment L hx hy ord (fun z hz ↦ off z (.inr hz)))
    (OuterReturns.walk_trans
      (anchoredFenceFromDenseContacts_aux_segment Q mem (FenceTraversals.finish_mem _)
        (LinkageWall.end_last _ mem) (fun z hz ↦
          off z (.inl (.inr ((anchoredFenceFromDenseContacts_aux_member R).mp hz))))) tail)

omit [Fintype V] [Fintype E] in
/- After deleting closed subwalks, count surviving visits by their
support. The old head or tail contributes four. Distinct references
contribute at most one, and so do distinct paths of the mate-free linkage. -/

private lemma anchoredFenceFromDenseContacts_aux_load
    (U P : Fin n → Path (cover H)) {m : ℕ} {R : Fin m → Path Ψ}
    {Z : Set (State V)} (L : DirectedPaths.Linkage (linkingMarks_aux_graph Ψ) k)
    (e : Fin n ↪ Fin m) (f : Fin n ↪ Fin k) (hp : CongestionAtMost P 4)
    (ref : References A R) (hz : MateFree Z) (hs : ∀ z, L.UsesVertex z → z ∈ Z)
    (sub : ∀ i, (U i).states ⊆ (P i).states ∪ (R (e i)).states ∪
      {z | z ∈ (L.paths (f i)).verts}) : CongestionAtMost U 6 := by
  intro v
  let visit := fun p : Σ i, Fin ((U i).length+1) ↦ (U p.1).vertex p.2
  let hits := fun S : Fin n → Set (State V) ↦ {p | (visit p).1 = v ∧ visit p ∈ S p.1}
  have inj {p q : Σ i, Fin ((U i).length+1)} (he : p.1 = q.1) (eq : visit p = visit q) : p = q := by
    rcases p with ⟨i,j⟩
    rcases q with ⟨l,t⟩
    change i = l at he
    subst l
    exact congrArg (Sigma.mk i) ((U i).simple eq)
  have bound : (hits fun i ↦ (P i).states).ncard ≤ 4 := by
    let g := fun p : Σ i, Fin ((U i).length+1) ↦ (⟨p.1,Function.invFun (P p.1).vertex (visit p)⟩ :
      Σ i, Fin ((P i).length+1))
    have val (p) (h : p ∈ hits fun i ↦ (P i).states) :
        (P (g p).1).vertex (g p).2 = visit p := Function.invFun_eq h.2
    refine le_trans (Set.ncard_le_ncard_of_injOn g ?_ ?_) (hp v)
    · intro p h
      exact (congrArg Prod.fst (val p h)).trans h.1
    · intro p h q h' he
      have same := congrArg Sigma.fst he
      exact inj same ((val p h).symm.trans (by rw [he,val q h']))
  have one : (hits fun i ↦ (R (e i)).states).ncard ≤ 1 := by
    refine Set.ncard_le_one_iff_subsingleton.mpr ?_
    intro p h q g
    have eq := h.1.trans g.1.symm
    have he : e p.1 = e q.1 := by
      by_contra ne
      exact Set.disjoint_left.mp (ref.2.1 ne) ⟨_,h.2,rfl⟩ ⟨_,g.2,eq.symm⟩
    exact inj (e.injective he) (ref.1 _ h.2 (he.symm ▸ g.2) eq)
  have two : (hits fun i ↦ {z | z ∈ (L.paths (f i)).verts}).ncard ≤ 1 := by
    refine Set.ncard_le_one_iff_subsingleton.mpr ?_
    intro p h q g
    have eq := hz (hs _ ⟨f p.1,h.2⟩) (hs _ ⟨f q.1,g.2⟩) (h.1.trans g.1.symm)
    exact inj (f.injective (Classical.byContradiction fun ne ↦
      L.disjoint ne h.2 (eq.symm ▸ g.2))) eq
  refine le_trans (Set.ncard_le_ncard ?_) ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add bound one)) two))
  intro p h
  rcases sub p.1 (Set.mem_range_self p.2) with (hp|hr)|hl
  · exact .inl (.inl ⟨h,hp⟩)
  · exact .inl (.inr ⟨h,hr⟩)
  · exact .inr ⟨h,hl⟩

private lemma anchoredFenceFromDenseContacts_aux_anchor {m : ℕ}
    {R : Fin m → Path Ψ} {Z : Set (State V)} (ref : References A R)
    (L : DirectedPaths.Linkage (linkingMarks_aux_graph Ψ) k)
    (hz : MateFree Z) (hs : ∀ z, L.UsesVertex z → z ∈ Z)
    (C : Fin n → Path Ψ) (f g : Fin n ↪ Fin m) (be te : Fin n ↪ Fin k)
    (u v : Fin n → State V)
    (bot : ∀ i, u i ∈ (anchoredFenceFromDenseContacts_aux_dir (R (f i))).verts ∧
      (C i).last ∈ (L.paths (be i)).verts ∧ u i ∈ (L.paths (be i)).verts ∧
      FenceTraversals.pos (L.paths (be i)) (C i).last ≤ FenceTraversals.pos (L.paths (be i)) (u i))
    (top : ∀ i, v i ∈ (anchoredFenceFromDenseContacts_aux_dir (R (g i))).verts ∧
      v i ∈ (L.paths (te i)).verts ∧ (C i).first ∈ (L.paths (te i)).verts ∧
      FenceTraversals.pos (L.paths (te i)) (v i) ≤ FenceTraversals.pos (L.paths (te i)) (C i).first) :
    Anchored A C 6 := by
  obtain ⟨P,Q,ends,hp,hq⟩ := ref.2.2
  choose U us ut hu using fun i ↦ anchoredFenceFromDenseContacts_aux_head
    (P (g i)) (R (g i)) (L.paths (te i)) (ends _).2.1 (top i).1
    (top i).2.1 (top i).2.2.1 (top i).2.2.2
  choose W ws wt hw using fun i ↦ anchoredFenceFromDenseContacts_aux_tail
    (Q (f i)) (R (f i)) (L.paths (be i)) (ends _).2.2.1 (bot i).1
    (bot i).2.1 (bot i).2.2.1 (bot i).2.2.2
  exact ⟨U,W,fun i ↦ ⟨by rw [us]; exact (ends _).1,ut i,ws i,
    by rw [wt]; exact (ends _).2.2.2⟩,
    anchoredFenceFromDenseContacts_aux_load U (fun i ↦ P (g i)) L g te
      (simultaneousRepresentatives_aux_cong hp g.injective) ref hz hs hu,
    anchoredFenceFromDenseContacts_aux_load W (fun i ↦ Q (f i)) L f be
      (simultaneousRepresentatives_aux_cong hq f.injective) ref hz hs hw⟩

set_option maxHeartbeats 600000 in
private lemma anchoredFenceFromDenseContacts_aux_finish {m s : ℕ}
    (hs : 2 ≤ s) (ha : 0 < a) (hb : 0 < b) (ra : a ≤ s) (cb : b ≤ s)
    (R : Fin m → Path Ψ) (Q : DirectedPaths.Linkage (linkingMarks_aux_graph Ψ) m)
    (T : LinkageWall.Traversals Q (fenceK s) (s + fenceW s + s)) (Z : Set (State V))
    (ref : References A R) (sub : ∀ i, (Q.paths i).IsSubpath (anchoredFenceFromDenseContacts_aux_dir (R i)))
    (hz : MateFree Z) (zs : Z ⊆ Ψ.states) (onZ : ∀ x,
      (LinkageWall.Traversals.L T).UsesVertex x ∨ (LinkageWall.Traversals.C T).UsesVertex x → x ∈ Z) :
    HasAnchoredFence Ψ A a b 6 := by
  let L := LinkageWall.Traversals.L T
  let C := FenceTraversals.restrictL (LinkageWall.Traversals.C T)
    (LinkageWall.center s (fenceW s)).toEmbedding
  obtain ⟨B,hull,F,_,support,starts,ends⟩ :=
    fenceFromOrderedTraversalsExplicit s hs _ _ L C
      (LinkageWall.middle_ordered (n := s) (w := fenceW s) T)
  have use (x) (h : F.UsesVertex x) : x ∈ Z := by
    rcases support x h with ⟨i,hi⟩|⟨j,hj⟩
    · exact onZ _ (.inl ⟨i,(hull i).1.sublist.subset hi⟩)
    · exact onZ _ (.inr ⟨LinkageWall.center s (fenceW s) j,hj⟩)
  obtain ⟨G,free,ports⟩ := anchoredFenceFromDenseContacts_aux_convert F hz zs use ha hb ra cb
  obtain ⟨be,eb⟩ := LinkageWall.choose_indices (g := fun i ↦ (B.paths i).finish)
    (LinkageWall.ends_inj F.cols) (fun i ↦ ends (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨te,et⟩ := LinkageWall.choose_indices (g := fun i ↦ (B.paths i).start)
    (LinkageWall.starts_inj F.cols) (fun i ↦ starts (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨f,g,u,v,access⟩ :=
    anchoredFenceFromDenseContacts_aux_ports (w := fenceW s) T B hull be te
  let l := Fin.castLEEmb cb
  refine ⟨G,free,anchoredFenceFromDenseContacts_aux_anchor ref L hz (fun z h ↦ onZ z (.inl h))
    G.col (l.trans f) (l.trans g) (l.trans be) (l.trans te) (u ∘ l) (v ∘ l) ?_ ?_⟩
  · intro i
    rw [(ports i).2,eb]
    exact ⟨(sub _).sublist.subset (access (l i)).1.1,(access (l i)).1.2⟩
  · intro i
    rw [(ports i).1,et]
    exact ⟨(sub _).sublist.subset (access (l i)).2.1,(access (l i)).2.2⟩

end

/-- Lemma K.5 (Anchored fence from dense contacts). If more than c_d(n,η) references
are dense for the lightest linkage, a mate-free subgraph of Ψ contains the prescribed
fence with anchoring congestion at most six. -/
theorem anchoredFenceFromDenseContacts (D : DenseContacts H q d b₀ r₀ n k η) :
    HasAnchoredFence D.Ψ D.A r₀ b₀ 6 := by
  let s := s₀ b₀ r₀
  have hs : 2 ≤ s := le_max_right _ _
  have ra : r₀ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have cb : b₀ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hw : 0 < s + fenceW s + s := lt_of_lt_of_le (by decide : 0 < 2)
    (hs.trans (Nat.le_add_left _ _))
  obtain ⟨hk,pos,hp,le⟩ := anchoredFenceFromDenseContacts_aux_numbers s hs
  have cap := anchoredFenceFromDenseContacts_aux_budget pos hp le n D.density.1 D.density.2
  obtain ⟨R,Q,T,Z,refs,sub,free,zs,mem⟩ :=
    anchoredFenceFromDenseContacts_aux_geometry D hk hw hp cap le_rfl
  exact anchoredFenceFromDenseContacts_aux_finish hs
    (lt_of_lt_of_le (by decide : 0 < 2) D.dimensions.2)
    (lt_of_lt_of_le (by decide : 0 < 2) D.dimensions.1) ra cb R Q T Z refs sub free zs mem

end
end GroupOptimization.DeltaModularIP.Words
end

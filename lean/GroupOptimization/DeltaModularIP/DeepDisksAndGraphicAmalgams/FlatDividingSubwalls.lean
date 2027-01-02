import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Passage

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set

variable {I : Type} {m k c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} {B : I → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_interior (L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) (i : flatDividingSubwalls_aux_inp r) :=
  i.H.verticesᶜ \ flatDividingSubwalls_aux_occupied (fun j ↦ L j i)

private theorem flatDividingSubwalls_aux_indexed.occupied {L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j)) :
    flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ flatDividingSubwalls_aux_occupied (fun j ↦ L j i)) := by
  apply (flatDividingSubwalls_aux_pred.some (P := flatDividingSubwalls_aux_rowAt P .vertices)
    (fun j z ↦ z.2 ∈ range (L j z.1).v) (fun j ↦ (key j).mask)).congr
  exact fun _ ↦ mem_iUnion.symm

-- Test one ordered pair of unused sets at a time. Success removes
-- both sets and adds a path. Failure for every pair is precisely
-- the obstruction used to separate the arms.
private theorem flatDividingSubwalls_aux_archive.augment [Finite I] (a : flatDividingSubwalls_aux_archive c d P)
    (walls : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    (edges : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ A i \ i.H.steps))
    (mask : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (B j))
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    {e : Fin k × Bool ↪ I} {L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j))
    (ok : ∀ i w, P i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i))
    (hit : ∀ {u v Q}, flatDividingSubwalls_aux_archive (r := r) u v Q → (∀ i w, Q i w → P i w) →
      ∀ (f : Fin (k+1) × Bool ↪ I) (M : Fin (k+1) → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G),
        (∀ j, flatDividingSubwalls_aux_indexed Q (M j)) →
        (∀ i w, Q i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) f (fun j ↦ M j i)) →
          flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h))
    (miss : ∀ {Q}, flatDividingSubwalls_aux_archive c d Q → (∀ i w, Q i w → P i w) →
      (∀ i w, Q i w → ∀ j ∉ range e, ∀ k ∉ range e, j ≠ k →
        ¬ flatDividingSubwalls_aux_joinable i.G (flatDividingSubwalls_aux_interior L i) (A i \ i.H.steps) (B j i) (B k i)) →
      flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have inside : flatDividingSubwalls_aux_maskKey P .vertices (flatDividingSubwalls_aux_interior L) :=
    (flatDividingSubwalls_aux_pred.neg walls).and (flatDividingSubwalls_aux_pred.neg (flatDividingSubwalls_aux_indexed.occupied key))
  let can (z : flatDividingSubwalls_aux_nextPair e) (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_joinable i.G
    (flatDividingSubwalls_aux_interior L i) (A i \ i.H.steps) (B (z.val false) i) (B (z.val true) i)
  have test (z : flatDividingSubwalls_aux_nextPair e) : flatDividingSubwalls_aux_trial r P (can z) :=
    a.joinable edges inside (mask _) (mask _)
  apply flatDividingSubwalls_aux_schedule.select a.stable.scratch can test
  · intro z
    obtain ⟨u,v,Q,T,run,g,keep,rank,path⟩ := (a.condition (can z)).passage
      (edges.restrict (fun _ _ q ↦ q.1)) (inside.restrict (fun _ _ q ↦ q.1))
      ((mask (z.val false)).restrict (fun _ _ q ↦ q.1))
      ((mask (z.val true)).restrict (fun _ _ q ↦ q.1)) (fun _ _ q ↦ q.2)
    have old : ∀ i w, Q i w → P i w := fun _ _ q ↦ (keep _ _ q).1
    apply run.seq
    apply hit g old (flatDividingSubwalls_aux_addPair z) (fun j i ↦ Fin.cases (T i) (fun k ↦ L k i) j)
    · intro j
      cases j using Fin.cases with
      | zero => exact rank
      | succ j => simpa only [Fin.cases_succ] using (key j).pull old
    exact fun _ _ q ↦ (ok _ _ (old _ _ q)).add (leaves _ _ (old _ _ q)) z (path _ _ q)
  apply miss (a.condition _) (fun _ _ q ↦ q.1)
  intro i w q j hj k hk ne
  let u : Bool ↪ I := ⟨fun b ↦ if b then k else j,by
    intro x y; cases x <;> cases y <;> simp [ne,Ne.symm ne]⟩
  let z : flatDividingSubwalls_aux_nextPair e := ⟨u,by intro b; cases b; exact hj; exact hk⟩
  exact q.2 z

end

section

open Set Shared Shared.WallGraph Shared.Tracks

variable {I J : Type} {m p k : ℕ}
  {H : Wall G (r+1)} {M : WallGraph.Drawing G.tail G.head univ (r+1)}
  {B : I → Set U} {f : U → J}

private theorem flatDividingSubwalls_aux_leaves.pull {J : Type} (b : flatDividingSubwalls_aux_leaves H m B) (e : J ↪ I) :
    flatDividingSubwalls_aux_leaves H m (B ∘ e) :=
  ⟨fun _ ↦ b.onWall _,fun _ _ ne ↦ b.gap (e.injective.ne ne),fun _ ↦ b.deep _⟩

-- Graph Minors XIII (9.2)(5), applying (7.4). Only the two marked
-- ends of each connector may lie on the wall.
private theorem flatDividingSubwalls_aux_leaves.chords (idx : flatDividingSubwalls_aux_index H M)
    (wide : 2*(spacing p+5) ≤ m)
    {D : Fin k × Bool → Set U} (b : flatDividingSubwalls_aux_leaves H m D)
    (x : Fin k × Bool → U) (S : Fin k → Set U)
    (whereAt : ∀ z, x z ∈ D z)
    (contact : ∀ j y, x (j,y) ∈ S j)
    (only : ∀ j v, v ∈ S j → v ∈ H.vertices → ∃ y, v = x (j,y))
    (conn : ∀ j, Tied G.tail G.head univ (S j))
    (apart : Pairwise fun j l ↦ Disjoint (S j) (S l))
    (read : ∀ j, flatDividingSubwalls_aux_respects f (S j)) :
    Nonempty (flatDividingSubwalls_aux_chords M f ∅ k 2 (spacing p)) := by
  choose z own using fun j ↦ idx.locate (b.onWall j (whereAt j))
  have owns j := idx.ownerOf (own j)
  refine ⟨⟨z,S,?_,?_,by simp,conn,fun j y ↦ ⟨_,contact j y,own (j,y)⟩,?_,apart,read⟩⟩
  · intro j
    have h := b.deep _ _ (whereAt j) _ (owns j)
    rw [idx.coords] at h
    unfold inside
    omega
  · intro j l closeBy
    by_contra ne
    have sep := b.gap ne _ (whereAt j) _ (whereAt l) _ _ (owns j) (owns l)
    rw [wallDist,idx.coords,idx.coords] at sep
    unfold Nat.dist at sep
    unfold far within close at closeBy
    omega
  intro j v mem u hu
  obtain ⟨w,hw,_⟩ := flatDividingSubwalls_aux_ownSome hu
  obtain ⟨y,rfl⟩ := only j v mem ((flatDividingSubwalls_aux_ranges idx).1.subset ⟨w,hw⟩)
  exact .inr ⟨y,Option.some.inj (hu.symm.trans (own _))⟩

private theorem flatDividingSubwalls_aux_matching.chords {A : Set E} {e : Fin k × Bool ↪ I}
    {L : Fin k → Path G} (a : flatDividingSubwalls_aux_matching H A B e L)
    (idx : flatDividingSubwalls_aux_index H M) (wide : 2*(spacing p+5) ≤ m) (b : flatDividingSubwalls_aux_leaves H m B)
    (read : ∀ j, flatDividingSubwalls_aux_respects f (range (L j).v)) :
    Nonempty (flatDividingSubwalls_aux_chords M f ∅ k 2 (spacing p)) := by
  let x (j : Fin k × Bool) := if j.2 then (L j.1).v (Fin.last _) else (L j.1).v 0
  apply flatDividingSubwalls_aux_leaves.chords idx wide (b.pull e) x _ _ _ _ (fun j ↦ flatDividingSubwalls_aux_tied _) a.dis read
  · rintro ⟨j,_|_⟩
    · exact (a.path j).start
    exact (a.path j).finish
  · intro j y
    cases y <;> exact mem_range_self _
  intro j v mem onWall
  by_cases h : v = (L j).v 0
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  by_contra ne
  exact (a.path j).inner ⟨mem,fun q ↦ q.elim h ne⟩ onWall

end

section

open Set Shared Shared.WallGraph Shared.Tracks

variable {I : Type} {m c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} {B : I → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_chords.noDefects {i : flatDividingSubwalls_aux_inp r} {J : Type} {f : Fin i.u → J}
    {M : WallGraph.Drawing i.G.tail i.G.head univ (r+1)} (many : 0 < p.choose 2)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (C : Nonempty (flatDividingSubwalls_aux_chords M f ∅ (p.choose 2) 2 (spacing p))) :
    ∃ A B, Model i.G (clique p) (flatDividingSubwalls_aux_extendBranch i.G A B) ∧
      (∀ j, flatDividingSubwalls_aux_respects f (A j)) ∧ ∀ j, flatDividingSubwalls_aux_respects f (B j) := by
  obtain ⟨C⟩ := C
  have h := C.deep (⟨0,many⟩,false)
  unfold inside at h
  exact C.assemble tags (by simp) (by omega)

private theorem flatDividingSubwalls_aux_registers.matched (R : flatDividingSubwalls_aux_registers c d P X)
    (many : 0 < p.choose 2) (wide : 2*(spacing p+5) ≤ m)
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    (e : Fin (p.choose 2) × Bool ↪ I)
    (L : Fin (p.choose 2) → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G)
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j))
    (ok : ∀ i w, P i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  apply R.bank.ordered R.M R.tags (fun j i ↦ flatDividingSubwalls_aux_pathRank (L j i)) key
  intro i w q J f tags known
  apply flatDividingSubwalls_aux_chords.noDefects (i := i) many tags
  apply (ok i w q).chords (R.idx i) wide (leaves i w q)
  intro j x y eq hx
  have mem := (flatDividingSubwalls_aux_pathRank.ranked (L j i)).mem
  exact (mem _).mp (known.onArm j _ _ eq ((mem _).mpr hx))

end

section

open Set Shared Shared.WallGraph

variable {I : Type} {m c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} {B : I → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_registers.host (R : flatDividingSubwalls_aux_registers c d P X) :
    flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices) := by
  apply (flatDividingSubwalls_aux_pred.table R.tags (fun z ↦ z ≠ none)).congr
  intro z
  erw [ne_eq,flatDividingSubwalls_aux_tagsNone (M := R.M z.1) z.2,not_not,(flatDividingSubwalls_aux_ranges (R.idx z.1)).1]
  rfl

-- A run of (9.2) needs at most binom(p,2) successful extensions.
-- Even the unsuccessful searches depend only on the fixed label set.
private theorem flatDividingSubwalls_aux_registers.maximal [Finite I] (R : flatDividingSubwalls_aux_registers c d P X)
    (many : 0 < p.choose 2) (wide : 2*(spacing p+5) ≤ m)
    (edges : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ A i \ i.H.steps))
    (mask : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (B j))
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    (miss : ∀ {a b Q}, flatDividingSubwalls_aux_registers a b Q X → (∀ i w, Q i w → P i w) →
      ∀ k, k < p.choose 2 → ∀ (e : Fin k × Bool ↪ I) (L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G),
      (∀ j, flatDividingSubwalls_aux_indexed Q (L j)) →
      (∀ i w, Q i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i)) →
      (∀ i w, Q i w → ∀ j ∉ range e, ∀ k ∉ range e, j ≠ k →
        ¬ flatDividingSubwalls_aux_joinable i.G (flatDividingSubwalls_aux_interior L i) (A i \ i.H.steps) (B j i) (B k i)) →
      flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  suffices go : ∀ fuel k, k + fuel = p.choose 2 →
      ∀ {a b Q}, flatDividingSubwalls_aux_registers a b Q X → (∀ i w, Q i w → P i w) →
      ∀ (e : Fin k × Bool ↪ I) (L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G),
      (∀ j, flatDividingSubwalls_aux_indexed Q (L j)) →
      (∀ i w, Q i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i)) →
      flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h) by
    exact go (p.choose 2) 0 (by omega) R (fun _ _ q ↦ q)
      ⟨fun j ↦ Fin.elim0 j.1,fun j ↦ Fin.elim0 j.1⟩ Fin.elim0
      (fun j ↦ Fin.elim0 j) (fun _ _ _ ↦ ⟨fun j ↦ Fin.elim0 j,fun j ↦ Fin.elim0 j⟩)
  intro fuel
  induction fuel with
  | zero =>
    intro k eq a b Q g prev e L key ok
    rw [Nat.add_zero] at eq
    subst k
    exact g.matched many wide (fun _ _ q ↦ leaves _ _ (prev _ _ q)) e L key ok
  | succ fuel ih =>
    intro k eq a b Q g prev e L key ok
    apply g.bank.augment (A := A) g.host (edges.restrict prev)
      (fun j ↦ (mask j).restrict prev) (fun _ _ q ↦ leaves _ _ (prev _ _ q)) key ok
    · intro u v T bank keep
      obtain ⟨Z⟩ := g.limit bank keep
      exact ih (k+1) (by omega) Z (fun _ _ q ↦ prev _ _ (keep _ _ q))
    intro T bank keep stop
    obtain ⟨Z⟩ := g.limit bank keep
    exact miss Z (fun _ _ q ↦ prev _ _ (keep _ _ q)) k (by omega) e L
      (fun j ↦ (key j).pull keep) (fun _ _ q ↦ ok _ _ (keep _ _ q)) stop

end

section

open Set

variable {I : Type} {m k c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} {B Y : I → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Graph Minors XIII (9.2)(2). For each unused inside set take
-- an arm ending there, stopped at the first old path or outside end.
private theorem flatDividingSubwalls_aux_archive.branches (a : flatDividingSubwalls_aux_archive c d P)
    (walls : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    (edges : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ A i \ i.H.steps))
    (mask : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (B j)) (outer : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (Y j))
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    (apart : ∀ j i w, P i w → Disjoint (Y j i) (B j i))
    (outside : ∀ j i w, P i w → flatDividingSubwalls_aux_joinable i.G i.H.verticesᶜ (A i \ i.H.steps) (B j i) (Y j i))
    {e : Fin k × Bool ↪ I} {L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j))
    (ok : ∀ i w, P i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i))
    (stop : ∀ i w, P i w → ∀ j ∉ range e, ∀ k ∉ range e, j ≠ k →
      ¬ flatDividingSubwalls_aux_joinable i.G (flatDividingSubwalls_aux_interior L i) (A i \ i.H.steps) (B j i) (B k i))
    (j : Fin n ↪ I) (free : ∀ x, j x ∉ range e) :
    ∃ u v Q, ∃ T : Fin n → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G,
      flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive u v Q ∧ (∀ i w, Q i w → P i w) ∧
      (∀ z, flatDividingSubwalls_aux_indexed Q (T z)) ∧
      (∀ i w, Q i w → flatDividingSubwalls_aux_bundle i.H m (A i) (fun z ↦ T z i)) ∧
      ∀ i w, Q i w → ∀ z, (T z i).v 0 ∈ flatDividingSubwalls_aux_occupied (fun x ↦ L x i) ∪ Y (j z) i ∧
        (T z i).v (Fin.last _) ∈ B (j z) i ∧
        ∀ v ∈ range (T z i).v, v ∈ flatDividingSubwalls_aux_occupied (fun x ↦ L x i) → v = (T z i).v 0 := by
  let D (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_occupied (fun x ↦ L x i)
  let Z (z : Fin n) (i : flatDividingSubwalls_aux_inp r) := D i ∪ Y (j z) i
  have read : flatDividingSubwalls_aux_maskKey P .vertices D := flatDividingSubwalls_aux_indexed.occupied key
  have inside : flatDividingSubwalls_aux_maskKey P .vertices (flatDividingSubwalls_aux_interior L) :=
    (flatDividingSubwalls_aux_pred.neg walls).and (flatDividingSubwalls_aux_pred.neg read)
  have src (z) : flatDividingSubwalls_aux_maskKey P .vertices (Z z) := flatDividingSubwalls_aux_pred.or read (outer _)
  obtain ⟨u,v,Q,run,bank,prev,paths⟩ := a.passages (Y := B ∘ j)
    edges inside src (fun _ ↦ mask _) (fun z i w p ↦ (outside (j z) i w p).symm.stop (D i))
    Finset.univ
  choose T rank spec using fun z ↦ paths z (Finset.mem_univ _)
  have clean (z i w) (q : Q i w) : Disjoint (D i) (B (j z) i) :=
    (ok _ _ (prev _ _ q)).unused (leaves _ _ (prev _ _ q)) (free z)
  refine ⟨u,v,Q,T,run,bank,prev,rank,?_,?_⟩
  · intro i w q
    apply ((leaves i w (prev _ _ q)).pull j).bundle (T := fun z ↦ Z z i) (D := D i)
    · exact fun z ↦ disjoint_union_left.mpr ⟨clean z i w q,apart _ _ _ (prev i w q)⟩
    · exact fun z ↦ spec z i w q
    exact fun _ _ ne ↦ stop _ _ (prev _ _ q) _ (free _) _ (free _) (j.injective.ne ne)
  intro i w q z
  have path := spec z i w q
  refine ⟨path.start,path.finish,?_⟩
  intro x hx used
  by_contra ne
  have last : x ≠ (T z i).v (Fin.last _) :=
    fun h ↦ Set.disjoint_left.mp (clean z i w q) used (h.symm ▸ path.finish)
  exact (path.inner ⟨hx,fun h ↦ h.elim ne last⟩).2 used

end

section

open Set

variable {N k l s : ℕ} {V : Type} [Fintype V]

-- Select one representative at each of s distinct starting points.
private theorem flatDividingSubwalls_aux_distinctStarts (x : Fin N → V) (S : Set V)
    (many : s ≤ (range x ∩ S).ncard) :
    ∃ j : Fin s ↪ Fin N, Injective (x ∘ j) ∧ ∀ a, x (j a) ∈ S := by
  obtain ⟨z⟩ := Embedding.nonempty_of_card_le (α := Fin s) (β := ↥(range x ∩ S))
    (by rw [Fintype.card_fin,fintypeCard_eq_ncard]; exact many)
  choose j eq using fun a ↦ (z a).property.1
  have inj : Injective (x ∘ j) := by
    intro a b h
    exact z.injective (Subtype.ext ((eq a).symm.trans (h.trans (eq b))))
  exact ⟨⟨j,fun _ _ h ↦ inj (congrArg x h)⟩,inj,fun a ↦ (eq a).symm ▸ (z a).property.2⟩

private theorem flatDividingSubwalls_aux_startCount (x : Fin N → V)
    (small : ∀ j : Fin l ↪ Fin N, ¬ ∃ v, ∀ k, v = x (j k)) :
    N ≤ (range x).ncard*l := by
  let F (v : range x) := {j | v.val = x j}
  have bound (v) : (F v).ncard ≤ l := by
    by_contra! bad
    obtain ⟨j,h⟩ := flatDividingSubwalls_aux_pick (t := l) (F v) bad.le
    exact small j ⟨v.val,h⟩
  have cover : (univ : Set (Fin N)) ⊆ ⋃ v, F v := fun j _ ↦
    mem_iUnion.mpr ⟨⟨x j,mem_range_self _⟩,rfl⟩
  have le := (ncard_le_ncard cover).trans ((ncard_iUnion_le_of_fintype F).trans
    (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ l) (fun v _ ↦ bound v)))
  simpa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_fin] using le

-- Graph Minors XIII (9.2)(3)–(4). Fewer than l arms at each point
-- leave many distinct points. Either sufficiently many are free or
-- sufficiently many lie on the same earlier path.
private theorem flatDividingSubwalls_aux_startCases (x : Fin N → V) (T : Set V) (W : Fin k → Set V)
    (small : ∀ j : Fin l ↪ Fin N, ¬ ∃ v, ∀ a, v = x (j a))
    (cover : ∀ j, x j ∈ T ∪ ⋃ a, W a)
    (large : (n+k*s)*l < N) :
    (∃ j : Fin n ↪ Fin N, Injective (x ∘ j) ∧ ∀ a, x (j a) ∈ T) ∨
    ∃ i, ∃ j : Fin s ↪ Fin N, Injective (x ∘ j) ∧ ∀ a, x (j a) ∈ W i := by
  by_cases yes : n ≤ (range x ∩ T).ncard
  · exact .inl (flatDividingSubwalls_aux_distinctStarts x T yes)
  right
  by_contra bad
  have few (i) : (range x ∩ W i).ncard ≤ s := by
    by_contra! big
    exact bad ⟨i,flatDividingSubwalls_aux_distinctStarts x (W i) big.le⟩
  have sub : range x ⊆ (range x ∩ T) ∪ ⋃ i, range x ∩ W i := by
    rintro _ ⟨j,rfl⟩
    rcases cover j with h|h
    · exact .inl ⟨mem_range_self _,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact .inr (mem_iUnion.mpr ⟨i,mem_range_self _,hi⟩)
  have size : (⋃ i, range x ∩ W i).ncard ≤ k*s := by
    refine (ncard_iUnion_le_of_fintype _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (f := fun i ↦ (range x ∩ W i).ncard) (g := fun _ ↦ s) (fun i _ ↦ few i)
  have le := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  exact large.not_ge ((flatDividingSubwalls_aux_startCount x small).trans (Nat.mul_le_mul_right l (by omega)))

end

section

open Set

variable {I : Type} {N m c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {H : Wall G (r+1)} {A : Set E} {L : I → Path G}

private theorem flatDividingSubwalls_aux_bundle.disjoint (b : flatDividingSubwalls_aux_bundle H m A L)
    (j : Fin n ↪ I) (dist : Injective fun k ↦ (L (j k)).v 0) :
    Pairwise fun a t ↦ Disjoint (range (L (j a)).v) (range (L (j t)).v) := by
  intro a t ne
  refine Set.disjoint_left.mpr fun v x y ↦ ne (dist ?_)
  exact (b.only (j.injective.ne ne) v x y).symm.trans
    (b.only (j.injective.ne (Ne.symm ne)) v y x)

private def flatDividingSubwalls_aux_separateArms (T : Fin N → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G)
    (j : Fin n ↪ Fin N) (i : flatDividingSubwalls_aux_inp r) :=
  (∀ z, (T (j z) i).v 0 ∈ i.H.vertices) ∧
  Pairwise (fun z w ↦ Disjoint (range (T (j z) i).v) (range (T (j w) i).v))

private theorem flatDividingSubwalls_aux_trial.separateArms (a : flatDividingSubwalls_aux_archive c d P)
    (wall : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    {T : Fin N → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    (key : ∀ z, flatDividingSubwalls_aux_indexed P (T z)) (j : Fin n ↪ Fin N) :
    flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_separateArms T j) := by
  have test (z) : flatDividingSubwalls_aux_trial r P (fun i ↦ (T (j z) i).v 0 ∈ i.H.vertices) := by
    apply (flatDividingSubwalls_aux_trial.someRow a.stable (flatDividingSubwalls_aux_pred.and (key (j z)).first wall)).congr
    intro i
    change (∃ v, v ∈ ({(T (j z) i).v 0} : Set (Fin i.u)) ∧ v ∈ i.H.vertices) ↔ _
    simp
  let D := {p : Fin n × Fin n // p.1 ≠ p.2}
  let pair (z : D) (i : flatDividingSubwalls_aux_inp r) :=
    Disjoint (range (T (j z.val.1) i).v) (range (T (j z.val.2) i).v)
  have all := flatDividingSubwalls_aux_trial.all (R := pair) a.stable.scratch fun z ↦
    flatDividingSubwalls_aux_trial.disjoint a.stable (key _).mask (key _).mask
  apply (flatDividingSubwalls_aux_trial.and a.stable.scratch (flatDividingSubwalls_aux_trial.all a.stable.scratch
    (R := fun z i ↦ (T (j z) i).v 0 ∈ i.H.vertices) test) all).congr
  intro i
  exact and_congr_right fun _ ↦
    ⟨fun h a b ne ↦ h ⟨(a,b),ne⟩,fun h z ↦ h z.property⟩

end

section

open Set Shared Shared.WallGraph

variable {I J : Type} {m k p : ℕ} {H : Wall G (r+1)}
  {A : Set E} {L : I → Path G} {f : U → J} {R : Path G} {x : U → ℕ}

private theorem flatDividingSubwalls_aux_middleBand (rank : flatDividingSubwalls_aux_rankedArm R x)
    (first : R.v 0 ∈ H.vertices) (last : R.v (Fin.last _) ∈ H.vertices)
    (inner : R.internal ⊆ H.verticesᶜ)
    {u v} (a : u ∈ range R.v) (b : v ∈ range R.v)
    (left : u ∉ H.vertices) (right : v ∉ H.vertices) :
    flatDividingSubwalls_aux_band R x u v ⊆ H.verticesᶜ := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have lo : i ≠ 0 := fun h ↦ left (h.symm ▸ first)
  have hi : j ≠ Fin.last _ := fun h ↦ right (h.symm ▸ last)
  rintro z ⟨hz,l,r⟩
  refine inner ⟨hz,?_⟩
  rintro (eq|eq)
  · rw [eq,rank.1,rank.1] at l
    simp only [Fin.val_zero] at l
    exact lo (Fin.ext (by simp only [Fin.val_zero]; omega))
  rw [mem_singleton_iff.mp eq,rank.1,rank.1] at r
  simp only [Fin.val_last] at r
  exact hi (Fin.ext (by simp only [Fin.val_last]; omega))

-- Pair consecutive contacts as in (7.5). This implements the path
-- case of (9.2)(4) without deleting any part of the original wall.
private theorem flatDividingSubwalls_aux_bundle.spliced {M : WallGraph.Drawing G.tail G.head univ (r+1)}
    (b : flatDividingSubwalls_aux_bundle H m A L) (idx : flatDividingSubwalls_aux_index H M) (wide : 2*(spacing p+5) ≤ m)
    (rank : flatDividingSubwalls_aux_rankedArm R x) (read : flatDividingSubwalls_aux_respects f (range R.v))
    (first : R.v 0 ∈ H.vertices) (last : R.v (Fin.last _) ∈ H.vertices)
    (inner : R.internal ⊆ H.verticesᶜ) (e : Fin (2*k) ↪ I)
    (dist : Injective fun i ↦ (L (e i)).v 0)
    (off : ∀ i, (L (e i)).v 0 ∉ H.vertices)
    (only : ∀ i v, v ∈ range (L (e i)).v → v ∈ range R.v → v = (L (e i)).v 0)
    (cut : ∀ i, Nonempty (flatDividingSubwalls_aux_cut f (L (e i)) R x)) :
    Nonempty (flatDividingSubwalls_aux_chords M f ∅ k 2 (spacing p)) := by
  let C (i) := (cut i).some
  have atStart (i) : (C i).point = (L (e i)).v 0 :=
    only _ _ ((C i).sub (C i).start) (C i).contact
  have inj : Injective fun i ↦ x (C i).point := by
    intro i j eq
    exact dist ((atStart i).symm.trans
      ((rank.unique ((rank.mem _).mpr (C i).contact) eq).trans (atStart j)))
  obtain ⟨y,ord⟩ := flatDividingSubwalls_aux_sortedHits (2*k) (by rw [Nat.card_fin]) _ inj
  have yi : Injective y := fun _ _ eq ↦ ord.injective (congrArg (fun i ↦ x (C i).point) eq)
  let Z i := C (y i)
  have mono : StrictMono fun i ↦ x (Z i).point := ord
  have away (i) : (Z i).point ∉ H.vertices := by rw [show (Z i).point = _ from atStart (y i)]; exact off _
  let j : Fin k × Bool ↪ I :=
    ⟨fun z ↦ e (y (flatDividingSubwalls_aux_double z.1 z.2)),fun _ _ h ↦ flatDividingSubwalls_aux_double.inj (yi (e.injective h))⟩
  let D (u : Fin k) := flatDividingSubwalls_aux_splice (Z (flatDividingSubwalls_aux_double u false)) (Z (flatDividingSubwalls_aux_double u true))
  refine flatDividingSubwalls_aux_leaves.chords idx wide (b.leaves.pull j)
    (fun z ↦ (L (j z)).v (Fin.last _)) D (fun _ ↦ rfl) ?_ ?_
    (fun u ↦ flatDividingSubwalls_aux_splice.connected _ _ rank (mono (flatDividingSubwalls_aux_double.ordered u)).le)
    (flatDividingSubwalls_aux_splice.pairs (P := fun i ↦ L (e (y i))) Z mono
      (fun _ _ ne ↦ (b.disjoint e dist (yi.ne ne)).mono (Z _).sub (Z _).sub))
    (fun _ ↦ flatDividingSubwalls_aux_splice.read _ _ read)
  · intro u a
    cases a
    · exact .inl (.inl (Z (flatDividingSubwalls_aux_double u false)).finish)
    exact .inr (Z (flatDividingSubwalls_aux_double u true)).finish
  intro u v hv wall
  have endOnly (a) (h : v ∈ (Z (flatDividingSubwalls_aux_double u a)).tail) :
      v = (L (j (u,a))).v (Fin.last _) := by
    by_contra ne
    have start : v ≠ (L (j (u,a))).v 0 := fun eq ↦ off _ (eq ▸ wall)
    exact Set.disjoint_left.mp (b.clear (j (u,a))) ⟨(Z _).sub h,fun h ↦ h.elim start ne⟩ wall
  rcases hv with (a|mid)|a
  · exact ⟨false,endOnly false a⟩
  · exact (flatDividingSubwalls_aux_middleBand rank first last inner (Z _).contact (Z _).contact
      (away _) (away _) mid wall).elim
  exact ⟨true,endOnly true a⟩

end

section

open Set Shared Shared.WallGraph

variable {I : Type} {N k l m c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} {B : I → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {L : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G} {T : Fin N → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

-- Graph Minors XIII (9.2)(4). If neither a high-valency vertex
-- nor n disjoint wall paths were found, enough arms attach to the
-- interior of one path to apply the pairing construction of (7.5).
private theorem flatDividingSubwalls_aux_registers.spine (R : flatDividingSubwalls_aux_registers c d P X)
    (many : 0 < p.choose 2) (wide : 2*(spacing p+5) ≤ m)
    (large : (n+k*(2*p.choose 2))*l < N)
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j)) (rank : ∀ z, flatDividingSubwalls_aux_indexed P (T z))
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    {e : Fin k × Bool ↪ I}
    (old : ∀ i w, P i w → flatDividingSubwalls_aux_matching i.H (A i) (fun j ↦ B j i) e (fun j ↦ L j i))
    (arms : ∀ i w, P i w → flatDividingSubwalls_aux_bundle i.H m (A i) (fun z ↦ T z i))
    (contact : ∀ i w, P i w → ∀ z, (T z i).v 0 ∈ flatDividingSubwalls_aux_occupied (fun j ↦ L j i) ∪ i.H.vertices)
    (first : ∀ i w, P i w → ∀ z v, v ∈ range (T z i).v →
      v ∈ flatDividingSubwalls_aux_occupied (fun j ↦ L j i) → v = (T z i).v 0)
    (small : ∀ i w, P i w → ∀ j : Fin l ↪ Fin N, ¬ flatDividingSubwalls_aux_hub T j i)
    (miss : ∀ i w, P i w → ∀ j : Fin n ↪ Fin N, ¬ flatDividingSubwalls_aux_separateArms T j i) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let U := Sum.elim L T
  have indexed (j) : flatDividingSubwalls_aux_indexed P (U j) := by cases j with
    | inl x => exact key x
    | inr x => exact rank x
  let a (j) (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_pathRank (U j i)
  apply R.bank.ordered R.M R.tags a indexed
  intro i w q J f tags known
  let x (z : Fin N) := (T z i).v 0
  let W (j : Fin k) := range (L j i).v \ i.H.vertices
  have cover (z) : x z ∈ i.H.vertices ∪ ⋃ j, W j := by
    by_cases h : x z ∈ i.H.vertices
    · exact .inl h
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((contact i w q z).resolve_right h)
    exact .inr (mem_iUnion.mpr ⟨j,hj,h⟩)
  have b := arms i w q
  rcases flatDividingSubwalls_aux_startCases x _ W (small i w q) cover large with ⟨j,inj,wall⟩|⟨u,j,inj,meets⟩
  · exact (miss i w q j ⟨wall,b.disjoint j inj⟩).elim
  have path := (old i w q).path u
  have order (j) : flatDividingSubwalls_aux_rankedArm (U j i) (a j i) := flatDividingSubwalls_aux_pathRank.ranked _
  have read : flatDividingSubwalls_aux_respects f (range (L u i).v) := by
    intro v y eq h
    have mem := (order (.inl u)).mem
    exact (mem _).mp (known.onArm _ _ _ eq ((mem _).mpr h))
  apply flatDividingSubwalls_aux_chords.noDefects (i := i) many tags
  refine b.spliced (R.idx i) wide (order (.inl u)) read
    ((leaves i w q).onWall _ path.start) ((leaves i w q).onWall _ path.finish) path.inner
    j inj (fun z ↦ (meets z).2) ?_ ?_
  · exact fun z v hv sub ↦ first i w q _ v hv (mem_iUnion.mpr ⟨u,sub⟩)
  intro z
  exact known.cut (j := .inr (j z)) (k := .inl u)
    (order (.inr (j z))) (order (.inl u)) ⟨_,mem_range_self 0,(meets z).1⟩

end

section

open Set Shared Shared.WallGraph

variable {N k l m c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {B Y : Fin k → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_armCount (p l n : ℕ) := (n+p.choose 2*(2*p.choose 2))*l+1

private def flatDividingSubwalls_aux_demand (p l n : ℕ) := 2*p.choose 2+flatDividingSubwalls_aux_armCount p l n

-- The numerical choices for (9.2)(4) allow for all the interior
-- sets used up as ends in the initial maximal family.
private theorem flatDividingSubwalls_aux_unusedSets (e : Fin N × Bool ↪ Fin k) (limit : N < p.choose 2)
    (large : flatDividingSubwalls_aux_demand p l n ≤ k) :
    ∃ j : Fin (flatDividingSubwalls_aux_armCount p l n) ↪ Fin k, ∀ z, j z ∉ range e := by
  have card : (range e).ncard = N*2 := by
    rw [ncard_range_of_injective e.injective,Nat.card_prod,Nat.card_fin]
    simp
  have room := ncard_add_ncard_compl (range e)
  rw [Nat.card_fin] at room
  unfold flatDividingSubwalls_aux_demand at large
  exact flatDividingSubwalls_aux_pick (t := flatDividingSubwalls_aux_armCount p l n) (range e)ᶜ (by omega)

-- If an arm ends at an earlier endpoint on the wall, that endpoint
-- lies in a different sampled wall. Thus every arm with both ends
-- on the wall still goes from the outside to the chosen inside set.
private theorem flatDividingSubwalls_aux_matching.outside {H : Wall G (r+1)} {A : Set E}
    {B Y : Fin k → Set U} {e : Fin N × Bool ↪ Fin k} {L : Fin N → Path G}
    (old : flatDividingSubwalls_aux_matching H A B e L) (sub : Pairwise fun j z ↦ B j ⊆ Y z)
    {j} (unused : j ∉ range e) {v : U}
    (hit : v ∈ flatDividingSubwalls_aux_occupied L ∪ Y j) (wall : v ∈ H.vertices) : v ∈ Y j := by
  rcases hit with oldPath|yes
  · obtain ⟨a,h⟩ := mem_iUnion.mp oldPath
    rcases (old.path a).all h with (off|x)|x
    · exact (off wall).elim
    · exact sub (fun eq ↦ unused ⟨(a,false),eq⟩) x
    exact sub (fun eq ↦ unused ⟨(a,true),eq⟩) x
  exact yes

-- Graph Minors XIII (9.2), end of (4). Produce the star, a
-- clique, or the disjoint escape paths required for (5)–(8).
set_option maxHeartbeats 1200000 in
private theorem flatDividingSubwalls_aux_registers.reduceArms (R : flatDividingSubwalls_aux_registers c d P X)
    (many : 0 < p.choose 2) (wide : 2*(spacing p+5) ≤ m) (pos : 0 < l)
    (large : flatDividingSubwalls_aux_demand p l n ≤ k)
    (edges : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ A i \ i.H.steps))
    (mask : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (B j)) (outer : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (Y j))
    (leaves : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i))
    (apart : ∀ j i w, P i w → Disjoint (Y j i) (B j i))
    (sub : ∀ i w, P i w → Pairwise fun j z ↦ B j i ⊆ Y z i)
    (onWall : ∀ j i w, P i w → Y j i ⊆ i.H.vertices)
    (outside : ∀ j i w, P i w → flatDividingSubwalls_aux_joinable i.G i.H.verticesᶜ (A i \ i.H.steps) (B j i) (Y j i))
    (star : ∀ {a b Q}, flatDividingSubwalls_aux_archive (r := r) a b Q → (∀ i w, Q i w → P i w) →
      flatDividingSubwalls_aux_saved l m Q A → flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h))
    (free : ∀ {a b Q}, flatDividingSubwalls_aux_registers a b Q X → (∀ i w, Q i w → P i w) →
      ∀ (F : Fin n ↪ Fin k) (T : Fin n → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G),
      (∀ j, flatDividingSubwalls_aux_indexed Q (T j)) →
      (∀ i w, Q i w → Pairwise (fun j z ↦ Disjoint (range (T j i).v) (range (T z i).v))) →
      (∀ j i w, Q i w →
        flatDividingSubwalls_aux_passage i.H.verticesᶜ (A i \ i.H.steps) (Y (F j) i) (B (F j) i) (T j i)) →
      flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  apply R.maximal (A := A) (B := B) many wide edges mask leaves
  intro a b Q g pre z bound e L key ok stop
  obtain ⟨j,unused⟩ := flatDividingSubwalls_aux_unusedSets e bound large
  obtain ⟨u,v,Z,T,run,bank,keep,rank,arms,ends⟩ := g.bank.branches (A := A) (B := B) (Y := Y)
    g.host (edges.restrict pre) (fun j ↦ (mask j).restrict pre) (fun j ↦ (outer j).restrict pre)
    (fun _ _ q ↦ leaves _ _ (pre _ _ q)) (fun _ _ _ q ↦ apart _ _ _ (pre _ _ q))
    (fun _ _ _ q ↦ outside _ _ _ (pre _ _ q)) key ok stop j unused
  apply run.seq
  apply bank.hubs rank arms pos
  · exact fun r up s ↦ star r (fun _ _ q ↦ pre _ _ (keep _ _ (up _ _ q))) s
  intro U ar back few
  have old : ∀ i w, U i w → Q i w := fun _ _ q ↦ keep _ _ (back _ _ q)
  have prior : ∀ i w, U i w → P i w := fun _ _ q ↦ pre _ _ (old _ _ q)
  obtain ⟨W⟩ := R.limit ar prior
  apply flatDividingSubwalls_aux_schedule.select ar.stable.scratch (fun f : Fin n ↪ _ ↦ flatDividingSubwalls_aux_separateArms T f)
    (fun f ↦ flatDividingSubwalls_aux_trial.separateArms ar W.host (fun k ↦ (rank k).pull back) f)
  · intro f
    apply free (W.whereIs _) (fun _ _ q ↦ prior _ _ q.1) (f.trans j)
      (fun x ↦ T (f x)) (fun x ↦ (rank _).pull (fun _ _ q ↦ back _ _ q.1))
      (fun _ _ q ↦ q.2.2)
    intro x i w q
    have b := arms i w (back _ _ q.1)
    obtain ⟨hit,finish,_⟩ := ends i w (back _ _ q.1) (f x)
    exact ⟨(ok i w (old _ _ q.1)).outside (Y := fun y ↦ Y y i)
      (sub i w (prior _ _ q.1)) (unused _) hit (q.2.1 x),finish,
      fun _ h ↦ Set.disjoint_left.mp (b.clear _) h,b.edges _⟩
  have room : (n+z*(2*p.choose 2))*l < flatDividingSubwalls_aux_armCount p l n :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ bound.le) _))
  apply (W.whereIs _).spine (L := L) (T := T) (A := A) (B := B) (e := e)
    (n := n) many wide room (fun x ↦ (key x).pull (fun _ _ q ↦ old _ _ q.1))
    (fun x ↦ (rank x).pull (fun _ _ q ↦ back _ _ q.1))
    (fun _ _ q ↦ leaves _ _ (prior _ _ q.1)) (fun _ _ q ↦ ok _ _ (old _ _ q.1))
    (fun _ _ q ↦ arms _ _ (back _ _ q.1)) ?_ ?_ (fun _ _ q ↦ few _ _ q.1) (fun _ _ q ↦ q.2)
  · exact fun i w q x ↦ ((ends i w (back i w q.1) x).1).imp_right
      (fun h ↦ onWall _ _ _ (prior _ _ q.1) h)
  exact fun i w q x ↦ (ends i w (back i w q.1) x).2.2

end

section

open Set

variable {δ p m : ℕ}

private def flatDividingSubwalls_aux_insiders (hh : 2 ≤ h) (g : flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  (flatDividingSubwalls_aux_wallAt hh g i).vertices \ (flatDividingSubwalls_aux_wallAt hh g i).rim

private def flatDividingSubwalls_aux_outsiders (hh : 2 ≤ h) (g : flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  i.H.vertices \ (flatDividingSubwalls_aux_wallAt hh g i).vertices

-- When applying (9.2) inside (9.6), the same buffer separates
-- different samples and keeps all their leaves away from the rim.
private theorem flatDividingSubwalls_aux_sheet.buffered (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Fin p × Fin p)
    {v} (hv : v ∈ (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i).vertices)
    (q) (hq : i.H.owns q v) :
    δ ≤ q.val.1 ∧ q.val.1+δ ≤ 2*(r+1) ∧ δ ≤ q.val.2 ∧ q.val.2+δ ≤ r+1 := by
  obtain ⟨u,eq⟩ : ∃ u, q = (s.maps j e).val u := by
    rcases hv with ⟨u,rfl⟩|path
    · exact ⟨u,regularSquare_aux_owners i.H hq (.inl rfl)⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp path
    exact ⟨a.val.val.1,regularSquare_aux_owners i.H hq
      (.inr ⟨flatDividingSubwalls_aux_routeMap i.H i.full.2.2 (s.maps j e) a.val,rfl,ha⟩)⟩
  rw [eq,s.coords]
  obtain ⟨a,b,c,d,_⟩ := u.property
  have fit := (s.arrays j).fits e.1 e.2
  have bx := fit.bigX
  have by' := fit.bigY
  have cx := (s.arrays j).coverX e.2
  have cy := (s.arrays j).coverY e.1
  have := s.room
  dsimp only
  omega

private theorem flatDividingSubwalls_aux_sheet.leaves (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h)
    (i : flatDividingSubwalls_aux_inp r) (f : Fin n → Fin p × Fin p) (le : m ≤ δ) :
    flatDividingSubwalls_aux_leaves i.H m (fun j ↦ flatDividingSubwalls_aux_insiders hh (flatDividingSubwalls_aux_samples s f j) i) := by
  constructor
  · intro j v h
    obtain ⟨q,owner,_⟩ := s.location hh i j (f j) h.1
    rcases owner with eq|⟨a,_,mem⟩
    · exact .inl ⟨q,eq.symm⟩
    exact .inr (mem_iUnion.mpr ⟨a,mem⟩)
  · intro j k ne x hx y hy u v hu hv
    exact le.trans_lt (s.far hh i ne (f j) (f k) hx.1 hy.1 u v hu hv)
  intro j v hv q hq
  have := s.buffered hh i j (f j) hv.1 q hq
  omega

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_registers.endMasks (R : flatDividingSubwalls_aux_registers c d P X)
    (hh : 2 ≤ h) (g : flatDividingSubwalls_aux_map (r+1) h) :
    flatDividingSubwalls_aux_maskKey P .vertices (flatDividingSubwalls_aux_insiders hh g) ∧
    flatDividingSubwalls_aux_maskKey P .vertices (flatDividingSubwalls_aux_outsiders hh g) := by
  have live : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (flatDividingSubwalls_aux_wallAt hh g i).vertices) := by
    apply (flatDividingSubwalls_aux_pred.table R.tags (flatDividingSubwalls_aux_inWall g)).congr
    exact fun z ↦ flatDividingSubwalls_aux_readVertices z.1.full.2.2 hh g (R.idx z.1) z.2
  have rim : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (flatDividingSubwalls_aux_wallAt hh g i).rim) := by
    apply (flatDividingSubwalls_aux_pred.table R.tags (flatDividingSubwalls_aux_inRim g)).congr
    exact fun z ↦ flatDividingSubwalls_aux_readRim z.1.full.2.2 hh g (R.idx z.1) z.2
  exact ⟨flatDividingSubwalls_aux_pred.and live (flatDividingSubwalls_aux_pred.neg rim),flatDividingSubwalls_aux_pred.and R.host (flatDividingSubwalls_aux_pred.neg live)⟩

private theorem flatDividingSubwalls_aux_registers.offWall (R : flatDividingSubwalls_aux_registers c d P X) :
    ∃ a b Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive a b Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_maskKey Q .edges (fun i ↦ flatDividingSubwalls_aux_allowed X i \ i.H.steps) := by
  obtain ⟨Q,up,B,old⟩ := R.bank.grow (c+1)
  obtain ⟨T,step,g,keep,cut⟩ := B.mark (by omega) (R.mask.restrict old)
  have pre : ∀ i w, T i w → P i w := fun _ _ p ↦ old _ _ (keep _ _ p)
  have left := cut .edges (fun z ↦ z.1.G.tail z.2) g.stable.tail
  have right := cut .edges (fun z ↦ z.1.G.head z.2) g.stable.head
  have steps := R.steps.restrict pre
  exact ⟨_,_,T,up.seq step,g,pre,
    ((left.neg.and right.neg).or steps).and (flatDividingSubwalls_aux_pred.neg steps)⟩

end


section

open Set Shared
open Shared.Wall (Site Link lo hi)

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

-- A scan between the two ends of a subdivided edge has to visit
-- every intermediate vertex if it uses only steps of that edge.
private theorem flatDividingSubwalls_aux_pathCover (A L : Path G)
    (first : A.v 0 = L.v 0) (last : A.v (Fin.last _) = L.v (Fin.last _))
    (sub : range L.e ⊆ range A.e) : range A.v ⊆ range L.v := by
  rintro _ ⟨j,rfl⟩
  by_contra miss
  have before (i : Fin (L.len+1)) : ∃ k < j, A.v k = L.v i := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨0,lt_of_le_of_ne (Fin.zero_le _) ?_,first⟩
      exact fun e ↦ miss ⟨0,first.symm.trans (congrArg A.v e)⟩
    | succ i ih =>
      obtain ⟨k,hk,eq⟩ := ih
      obtain ⟨a,ha⟩ := sub (mem_range_self i)
      have step := A.step a
      rw [ha] at step
      have pair : (A.v a.castSucc = L.v i.castSucc ∧ A.v a.succ = L.v i.succ) ∨
          (A.v a.succ = L.v i.castSucc ∧ A.v a.castSucc = L.v i.succ) := by
        rcases step with ⟨x,y⟩|⟨x,y⟩ <;> rcases L.step i with ⟨u,v⟩|⟨u,v⟩ <;> grind
      have diff : a.succ.val = a.castSucc.val+1 := rfl
      rcases pair with ⟨s,t⟩|⟨s,t⟩
      · have e := A.v.injective (s.trans eq.symm)
        have ne : a.succ ≠ j := fun h ↦ miss ⟨_,t.symm.trans (congrArg A.v h)⟩
        exact ⟨a.succ,by omega,t⟩
      have e := A.v.injective (s.trans eq.symm)
      exact ⟨a.castSucc,by omega,t⟩
  obtain ⟨k,hk,eq⟩ := before (Fin.last _)
  exact (not_lt_of_ge (Fin.le_last j)) ((A.v.injective (eq.trans last.symm)) ▸ hk)

private def flatDividingSubwalls_aux_linkRoom (M : WallGraph.Drawing G.tail G.head univ r) (e : Link r) :=
  {v | flatDividingSubwalls_aux_tags M v = some (.inr e)}

private theorem flatDividingSubwalls_aux_index.onLink (idx : flatDividingSubwalls_aux_index H M) (e : Link r) :
    (H.route (idx.t e)).internal = flatDividingSubwalls_aux_linkRoom M e ∧
    (H.route (idx.t e)).between (M.nodes (.inl (lo r e))) (M.nodes (.inl (hi r e))) := by
  constructor
  · rw [← idx.mid]
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      exact flatDividingSubwalls_aux_tagAt _
    intro hv
    change flatDividingSubwalls_aux_tags M v = some (.inr e) at hv
    have live : v ∈ range M.nodes := by
      by_contra h
      rw [(flatDividingSubwalls_aux_tagsNone _).mpr h] at hv
      contradiction
    obtain ⟨u|⟨l,j⟩,rfl⟩ := live
    · simp [flatDividingSubwalls_aux_tagAt,flatDividingSubwalls_aux_tagOf] at hv
    rw [flatDividingSubwalls_aux_tagAt] at hv
    have eq : l = e := Sum.inr.inj (Option.some.inj hv)
    subst l
    exact ⟨j,rfl⟩
  have h := H.ends (idx.t e)
  rw [idx.ends] at h
  rw [idx.nodes,idx.nodes]
  exact h

private def flatDividingSubwalls_aux_along (M : WallGraph.Drawing G.tail G.head univ r)
    (e : Link r) (L : Path G) :=
  (flatDividingSubwalls_aux_linkRoom M e ⊆ range L.v) ∧
    ∀ v ∈ range L.v, flatDividingSubwalls_aux_onLink e (flatDividingSubwalls_aux_tags M v)

private theorem flatDividingSubwalls_aux_index.along (idx : flatDividingSubwalls_aux_index H M) (e : Link r) (L : Path G)
    (path : flatDividingSubwalls_aux_passage (flatDividingSubwalls_aux_linkRoom M e) H.steps
      {M.nodes (.inl (lo r e))} {M.nodes (.inl (hi r e))} L) :
    flatDividingSubwalls_aux_along M e L := by
  have all (v) (hv : v ∈ range L.v) : flatDividingSubwalls_aux_onLink e (flatDividingSubwalls_aux_tags M v) := by
    rcases path.all hv with (h|h)|h
    · rw [show flatDividingSubwalls_aux_tags M v = _ from h]
      exact rfl
    · rw [mem_singleton_iff.mp h,flatDividingSubwalls_aux_tagAt]
      exact .inl rfl
    rw [mem_singleton_iff.mp h,flatDividingSubwalls_aux_tagAt]
    exact .inr rfl
  obtain ⟨mid,x,y⟩ := idx.onLink e
  refine ⟨?_,all⟩
  rw [← mid]
  refine sdiff_subset.trans (flatDividingSubwalls_aux_pathCover _ L (x.trans (mem_singleton_iff.mp path.start).symm)
    (y.trans (mem_singleton_iff.mp path.finish).symm) ?_)
  rw [← idx.steps]
  rintro _ ⟨j,rfl⟩
  exact (flatDividingSubwalls_aux_linkRead e _ ((flatDividingSubwalls_aux_ranges idx).2.symm.subset (path.edges (mem_range_self j)))).mp
    ((flatDividingSubwalls_aux_bothEnds (L.step j)).mpr ⟨all _ (mem_range_self _),all _ (mem_range_self _)⟩)

end

section

open Set Shared
open Shared.Wall (Site Link lo hi)

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Graph Minors XIII (9.2)(7). Recover the order on each subdivided
-- link once, so that adjacent contacts can be paired without overlap.
private theorem flatDividingSubwalls_aux_registers.linkRanks (R : flatDividingSubwalls_aux_registers c d P X)
    (K : Finset (Link (r+1))) :
    ∃ a b Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive a b Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ e ∈ K, ∃ L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G, flatDividingSubwalls_aux_indexed Q L ∧
        ∀ i w, Q i w → flatDividingSubwalls_aux_along (R.M i) e (L i) := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨_,_,P,(flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ h ↦ h)).schedule,
      R.bank,fun _ _ h ↦ h,by simp⟩
  | @insert e K _ ih =>
    obtain ⟨_,_,Q,run,g,keep,paths⟩ := ih
    let S (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_linkRoom (R.M i) e
    let D (q : Site (r+1)) (i : flatDividingSubwalls_aux_inp r) : Set (Fin i.u) := {(R.M i).nodes (.inl q)}
    have room : flatDividingSubwalls_aux_maskKey P .vertices S := R.tags (some (.inr e))
    have site (q) : flatDividingSubwalls_aux_maskKey P .vertices (D q) :=
      (R.tags (some (.inl q))).congr fun _ ↦ flatDividingSubwalls_aux_rootIff q _
    have yes (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_joinable i.G (S i) i.H.steps (D (lo _ e) i) (D (hi _ e) i) := by
      obtain ⟨eq,ends⟩ := (R.idx i).onLink e
      have path : flatDividingSubwalls_aux_passage (S i) i.H.steps (D (lo _ e) i) (D (hi _ e) i)
          (i.H.route ((R.idx i).t e)) :=
        ⟨ends.1,ends.2,eq.subset,fun _ h ↦ mem_iUnion.mpr ⟨_,h⟩⟩
      exact path.joinable
    obtain ⟨a,b,T,L,step,z,old,key,path⟩ :=
      g.passage (R.steps.restrict keep) (room.restrict keep)
        ((site (lo _ e)).restrict keep) ((site (hi _ e)).restrict keep) (fun i _ _ ↦ yes i)
    refine ⟨a,b,T,run.seq step,z,fun _ _ q ↦ keep _ _ (old _ _ q),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact ⟨L,key,fun i w q ↦ (R.idx i).along _ _ (path i w q)⟩
    obtain ⟨M,rank,p⟩ := paths j h
    exact ⟨M,rank.pull old,fun _ _ q ↦ p _ _ (old _ _ q)⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {s g b p : ℕ} {J : Type}

-- The outermost row of blocks is left unused when the joining
-- paths in (9.2)(7) run along the boundary of the original wall.
private theorem flatDividingSubwalls_aux_tile.trim (v : Site r) (pos : 0 < b)
    (room : r < b*(g+3)) (deep : inside v (b*(s+8))) :
    ∃ q : Site g, v ∈ flatDividingSubwalls_aux_tile b q ∧ inside q s := by
  obtain ⟨q,mem,h⟩ := flatDividingSubwalls_aux_tile.locate (g := g+1) (s := s+3) v pos room deep
  unfold inside at h
  obtain ⟨z,x,y⟩ := (wallPoints g).2.1 (col q) (Tracks.row q)
    (by unfold Tracks.Point; split_ifs <;> omega)
  refine ⟨z,?_,by unfold inside; omega⟩
  simpa only [flatDividingSubwalls_aux_tile,x,y] using mem

private theorem flatDividingSubwalls_aux_tile.inset {q : Site g} {v : Site r}
    (pos : 0 < b) (room : b*(g+2) ≤ r) (mem : v ∈ flatDividingSubwalls_aux_tile b q) : inside v b := by
  obtain ⟨l,u,t,h⟩ := mem
  obtain ⟨x,X,y,Y,_⟩ := (wallPoints g).1 q
  have xl := Nat.le_mul_of_pos_right b x
  have yl := Nat.le_mul_of_pos_right b y
  have xu : b*(col q+2) ≤ b*(g+2)*2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have yu : b*(Tracks.row q+2) ≤ b*(g+2) := Nat.mul_le_mul_left _ (by omega)
  rw [show col q+2 = col q+1+1 from rfl,Nat.mul_succ] at xu
  rw [show Tracks.row q+2 = Tracks.row q+1+1 from rfl,Nat.mul_succ] at yu
  unfold inside
  omega

private def flatDividingSubwalls_aux_readable {u m : ℕ} (G : Graph (Fin u) (Fin m)) (f : Fin u → J) (p : ℕ) :=
  ∃ A B, Model G (clique p) (flatDividingSubwalls_aux_extendBranch G A B) ∧
    (∀ i, flatDividingSubwalls_aux_respects f (A i)) ∧ ∀ e, flatDividingSubwalls_aux_respects f (B e)

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M : WallGraph.Drawing Γ.tail Γ.head univ r} {f : Fin u → J}

-- Graph Minors XIII (7.3), (7.4) and (9.2)(7). The shallow
-- contacts are all in the component outside the smaller wall.
private theorem flatDividingSubwalls_aux_borderChords (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (wide : 2 ≤ b) (high : b*(2*spacing p+2) ≤ r)
    (q : Fin (p.choose 2) × Bool → Site r) (S : Fin (p.choose 2) → Set (Fin u))
    (deep : ∀ i, inside (q i) (b*(spacing p+8)))
    (sep : ∀ i j, far (b*(spacing p+1)) (q i) (q j) → i = j)
    (conn : ∀ e, Tied Γ.tail Γ.head univ (S e))
    (contact : ∀ e y, ∃ v ∈ S e, flatDividingSubwalls_aux_own M v = some (q (e,y)))
    (only : ∀ e v, v ∈ S e → ∀ z, flatDividingSubwalls_aux_own M v = some z → inside z b → ∃ y, z = q (e,y))
    (apart : Pairwise (fun e j ↦ Disjoint (S e) (S j)))
    (read : ∀ e, flatDividingSubwalls_aux_respects f (S e)) : flatDividingSubwalls_aux_readable Γ f p := by
  let g := r/b-2
  have pos : 0 < b := by omega
  have bound : 2*spacing p+2 ≤ r/b := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  have eq : r/b = g+2 := by unfold g; omega
  obtain ⟨up,down⟩ := flatDividingSubwalls_aux_quotient b r pos
  rw [eq] at up down
  have room := (Nat.mul_le_mul_left b (show g+1 ≤ g+2 by omega)).trans up
  obtain ⟨C⟩ := flatDividingSubwalls_aux_lanes.exists (D := (∅ : Set (Site r))) (k := 0) (by simp) wide room
  choose w mem good using fun i ↦ flatDividingSubwalls_aux_tile.trim (g := g) (q i) pos down (deep i)
  let j := flatDividingSubwalls_aux_pairNumber p
  let a (i : CliqueEdge p × Bool) := (j i.1,i.2)
  refine (C.mesh M tags).assemble (w ∘ a) (S ∘ j) (by omega) (fun i ↦ good _) ?_
    (fun i ↦ conn _) ?_ ?_ (fun _ _ ne ↦ apart (j.injective.ne ne)) (fun i ↦ read _)
  · intro i k near
    have e := sep _ _ (flatDividingSubwalls_aux_tile.near pos (mem (a i)) (mem (a k)) near)
    exact Prod.ext (j.injective (congrArg Prod.fst e)) (Prod.mk.inj e).2
  · intro i y
    obtain ⟨v,hv,owner⟩ := contact (j i) y
    exact ⟨v,hv,_,⟨mem _,.inl (by simp)⟩,owner⟩
  rintro e t ⟨v,hv,z,hz,owner⟩
  obtain ⟨y,rfl⟩ := only _ _ hv z owner (flatDividingSubwalls_aux_tile.inset pos up hz.1)
  exact ⟨y,flatDividingSubwalls_aux_tile.unique hz.1 (mem _) pos⟩

end

section

open Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {d k w : ℕ}

-- The finite selection in Graph Minors XIII (9.2)(8). Record
-- comparisons only. The number of colours is independent of the
-- height of the wall and of the lengths of the subdivisions.
private def flatDividingSubwalls_aux_steady {C : Type} (a : Fin k → Fin k → C) :=
  ∃ c, ∀ i j, i < j → a i j = c

private theorem flatDividingSubwalls_aux_steady.map {C D : Type} {a : Fin k → Fin k → C}
    (h : flatDividingSubwalls_aux_steady a) (f : C → D) : flatDividingSubwalls_aux_steady fun i j ↦ f (a i j) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨f v,fun i j lt ↦ congrArg f (hv i j lt)⟩

private theorem flatDividingSubwalls_aux_selectColors (C : Type) [Fintype C] [Nonempty C] (k : ℕ) :
    ∃ n : ℕ, ∀ c : Fin n → Fin n → C, ∃ a : Fin k ↪ Fin n,
      flatDividingSubwalls_aux_steady fun i j ↦ c (a i) (a j) := by
  let E := Fintype.equivFin C
  obtain ⟨n,ram⟩ := DirectedPaths.pairRamsey (Fintype.card C) k Fintype.card_pos
  refine ⟨n,fun c ↦ ?_⟩
  obtain ⟨T,size,v,h⟩ := ram n le_rfl (fun i j _ ↦ E (c i j))
  let a := T.orderEmbOfFin size
  exact ⟨a.toEmbedding,E.symm v,fun i j lt ↦ E.eq_symm_apply.mpr
    (h _ (T.orderEmbOfFin_mem size i) _ (T.orderEmbOfFin_mem size j) (a.strictMono lt))⟩

private abbrev flatDividingSubwalls_aux_axisColor := Bool × Bool × Bool × Bool

private def flatDividingSubwalls_aux_axis (d w x y : ℕ) : flatDividingSubwalls_aux_axisColor :=
  (decide (x = y),decide (close d x y),decide (d ≤ x),decide (x+d ≤ w))

private def flatDividingSubwalls_aux_varies (d w : ℕ) (x : Fin k → ℕ) :=
  Pairwise (fun i j ↦ ¬ close d (x i) (x j)) ∧ ∀ i, d ≤ x i ∧ x i+d ≤ w

private theorem flatDividingSubwalls_aux_axis.thin (x : Fin (k+1) → ℕ) (many : 2*d+2 < k)
    (bounded : ∀ i, x i ≤ w)
    (h : flatDividingSubwalls_aux_steady fun i j ↦ flatDividingSubwalls_aux_axis d w (x i) (x j)) :
    (∀ i j : Fin k, x i.castSucc = x j.castSucc) ∨
      flatDividingSubwalls_aux_varies d w (fun i : Fin k ↦ x i.castSucc) := by
  obtain ⟨⟨eq,near,l,r⟩,same⟩ := h
  simp only [flatDividingSubwalls_aux_axis,Prod.mk.injEq] at same
  have pair (i j : Fin k) (diff : i ≠ j) :
      decide (x i.castSucc = x j.castSucc) = eq ∧
      decide (close d (x i.castSucc) (x j.castSucc)) = near := by
    rcases lt_or_gt_of_ne diff with lt|lt
    · have s := same i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr lt)
      exact ⟨s.1,s.2.1⟩
    have s := same j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr lt)
    constructor
    · rw [← s.1]
      exact decide_eq_decide.mpr eq_comm
    rw [← s.2.1]
    exact decide_eq_decide.mpr and_comm
  cases eq
  case true =>
    left
    intro i j
    by_cases e : i = j
    · rw [e]
    exact of_decide_eq_true (pair i j e).1
  right
  have inj : Injective fun i : Fin k ↦ x i.castSucc := by
    intro i j e
    by_contra diff
    exact of_decide_eq_false (pair i j diff).1 e
  have spread : Pairwise (fun i j : Fin k ↦ ¬ close d (x i.castSucc) (x j.castSucc)) := by
    cases near
    · exact fun i j e ↦ of_decide_eq_false (pair i j e).2
    let o : Fin k := ⟨0,by omega⟩
    have small (i : Fin k) : close d (x i.castSucc) (x o.castSucc) := by
      by_cases e : i = o
      · rw [e]; unfold close; omega
      exact of_decide_eq_true (pair i o e).2
    let a (i : Fin k) : Fin (2*d+1) :=
      ⟨x i.castSucc+d-x o.castSucc, by obtain ⟨_,_⟩ := small i; omega⟩
    have ai : Injective a := by
      intro i j e
      have eqv := congrArg Fin.val e
      dsimp only [a] at eqv
      obtain ⟨_,_⟩ := small i
      obtain ⟨_,_⟩ := small j
      apply inj
      dsimp only
      omega
    have bound := Fintype.card_le_of_injective a ai
    simp only [Fintype.card_fin] at bound
    omega
  refine ⟨spread,?_⟩
  have key (i : Fin k) := (same i.castSucc (Fin.last _) (Fin.castSucc_lt_last i)).2.2
  let u : Fin k := ⟨0,by omega⟩
  let v : Fin k := ⟨1,by omega⟩
  have no := spread (show u ≠ v by simp [u,v])
  unfold close at no
  have a := key u
  have b := key v
  have au := bounded u.castSucc
  have bv := bounded v.castSucc
  intro i
  have c := key i
  cases l <;> cases r <;> simp at a b c <;> omega

end

section

open Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {k d : ℕ}

-- A mixed near pair would force two of the separated inner ends
-- into the same small square. Use both orders of each comparison.
private theorem flatDividingSubwalls_aux_crossFree (a z : Fin k → Site r) (num : 3 ≤ k)
    (own : ∀ i, ¬ far d (a i) (z i))
    (sep : ∀ i j, far (2*d) (z i) (z j) → i = j)
    (fwd : flatDividingSubwalls_aux_steady fun i j ↦ decide (far d (a i) (z j)))
    (rev : flatDividingSubwalls_aux_steady fun i j ↦ decide (far d (a j) (z i))) :
    ∀ i j, ¬ far d (a i) (z j) := by
  let u : Fin k := ⟨0,by omega⟩
  let v : Fin k := ⟨1,by omega⟩
  let w : Fin k := ⟨2,by omega⟩
  have uv : u < v := by simp [u,v,Fin.lt_def]
  have vw : v < w := by simp [v,w,Fin.lt_def]
  have one (i j l) (x : far d (a i) (z j)) (y : far d (a i) (z l)) : j = l := by
    apply sep
    unfold far within close at *
    omega
  obtain ⟨b,h⟩ := fwd
  obtain ⟨c,g⟩ := rev
  cases b
  case true =>
    exact (vw.ne (one u v w (of_decide_eq_true (h _ _ uv))
      (of_decide_eq_true (h _ _ (uv.trans vw))))).elim
  cases c
  case true =>
    exact (uv.ne (one w u v (of_decide_eq_true (g _ _ (uv.trans vw)))
      (of_decide_eq_true (g _ _ vw)))).elim
  intro i j
  rcases lt_trichotomy i j with a|rfl|a
  · exact of_decide_eq_false (h _ _ a)
  · exact own _
  exact of_decide_eq_false (g _ _ a)

private def flatDividingSubwalls_aux_direction : flatDividingSubwalls_aux_tag r → Option Bool
  | some (.inr e) => some (decide (col (lo r e) = col (hi r e)))
  | _ => none

private theorem flatDividingSubwalls_aux_direction.unique (a b : flatDividingSubwalls_aux_tag r) (owner : flatDividingSubwalls_aux_owner a = flatDividingSubwalls_aux_owner b)
    (key : flatDividingSubwalls_aux_direction a = flatDividingSubwalls_aux_direction b) : a = b := by
  rcases a with _|(v|i) <;> rcases b with _|(w|j) <;>
    simp only [flatDividingSubwalls_aux_direction,flatDividingSubwalls_aux_owner,Option.some.injEq,reduceCtorEq,Sum.inl.injEq,
      Sum.inr.injEq] at owner key ⊢ <;> try contradiction
  · exact owner
  apply (simpleWall r).1.2
  left
  refine ⟨owner,(wallPoints r).2.2 _ _ ?_ ?_⟩
  all_goals
    have a := (wallSteps r _ _).mp (show ∃ e, lo r e = lo r i ∧ hi r e = hi r i from ⟨i,rfl,rfl⟩)
    have b := (wallSteps r _ _).mp (show ∃ e, lo r e = lo r j ∧ hi r e = hi r j from ⟨j,rfl,rfl⟩)
    rw [owner] at a key
    simp only [decide_eq_decide] at key
    omega

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {u m d k : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}

-- In (9.2), a and z denote the sites of the outside end and the
-- inside end respectively. A contact inside a link uses its first site.
private structure flatDividingSubwalls_aux_outlets (M : WallGraph.Drawing Γ.tail Γ.head univ r) (f : Fin u → J)
    (n d : ℕ) where
  L : Fin n → Path Γ
  a : Fin n → Site r
  z : Fin n → Site r
  start : ∀ i, flatDividingSubwalls_aux_own M ((L i).v 0) = some (a i)
  finish : ∀ i, flatDividingSubwalls_aux_own M ((L i).v (Fin.last _)) = some (z i)
  only : ∀ i v, v ∈ range (L i).v → v ∈ range M.nodes →
    v = (L i).v 0 ∨ v = (L i).v (Fin.last _)
  dis : Pairwise (fun i j ↦ Disjoint (range (L i).v) (range (L j).v))
  read : ∀ i, flatDividingSubwalls_aux_respects f (range (L i).v)
  deep : ∀ i, inside (z i) d
  sep : ∀ i j, far d (z i) (z j) → i = j
  trace : ∀ e, ∃ (R : Path Γ) (x : Fin u → ℕ), flatDividingSubwalls_aux_along M e R ∧
    flatDividingSubwalls_aux_rankedArm R x ∧ flatDividingSubwalls_aux_respects f (range R.v) ∧
    ∀ i, (range (L i).v ∩ range R.v).Nonempty → Nonempty (flatDividingSubwalls_aux_cut f (L i) R x)

private def flatDividingSubwalls_aux_outlets.pull (O : flatDividingSubwalls_aux_outlets M f n d) (g : Fin k ↪ Fin n) :
    flatDividingSubwalls_aux_outlets M f k d where
  L := O.L ∘ g
  a := O.a ∘ g
  z := O.z ∘ g
  start _ := O.start _
  finish _ := O.finish _
  only _ := O.only _
  dis _ _ ne := O.dis (g.injective.ne ne)
  read _ := O.read _
  deep _ := O.deep _
  sep _ _ h := g.injective (O.sep _ _ h)
  trace e := by
    obtain ⟨R,x,a,b,c,t⟩ := O.trace e
    exact ⟨R,x,a,b,c,fun i ↦ t (g i)⟩

private theorem flatDividingSubwalls_aux_outlets.source (O : flatDividingSubwalls_aux_outlets M f n d) :
    Injective fun i ↦ (O.L i).v 0 := by
  intro i j eq
  by_contra h
  exact Set.disjoint_left.mp (O.dis h) (mem_range_self 0) ⟨0,eq.symm⟩

private theorem flatDividingSubwalls_aux_outlets.contacts (O : flatDividingSubwalls_aux_outlets M f n d) (i) (v)
    (mem : v ∈ range (O.L i).v) (q) (eq : flatDividingSubwalls_aux_own M v = some q) :
    q = O.a i ∨ q = O.z i := by
  obtain ⟨x,h,_⟩ := flatDividingSubwalls_aux_ownSome eq
  rcases O.only i v mem ⟨x,h⟩ with rfl|rfl
  · exact .inl (Option.some.inj (eq.symm.trans (O.start i)))
  exact .inr (Option.some.inj (eq.symm.trans (O.finish i)))

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {u m d k p : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}

private def flatDividingSubwalls_aux_radius (p : ℕ) := 2*(spacing p+5)

private def flatDividingSubwalls_aux_strip (p : ℕ) := flatDividingSubwalls_aux_radius p+6

private def flatDividingSubwalls_aux_insetSize (p : ℕ) := flatDividingSubwalls_aux_strip p * (spacing p+8)

private theorem flatDividingSubwalls_aux_insetSize.large (p : ℕ) : 6*(spacing p+8) ≤ flatDividingSubwalls_aux_insetSize p :=
  Nat.mul_le_mul_right _ (Nat.le_add_left ..)

private theorem flatDividingSubwalls_aux_outlets.height (O : flatDividingSubwalls_aux_outlets M f n d) (pos : 0 < n) : 2*d ≤ r := by
  have h := O.deep ⟨0,pos⟩
  unfold inside at h
  omega

-- Graph Minors XIII (9.2)(5). Both ends of each chosen path are
-- deep and all the marked sites are mutually far apart.
private theorem flatDividingSubwalls_aux_outlets.distant (O : flatDividingSubwalls_aux_outlets M f n d)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (many : 0 < p.choose 2) (num : p.choose 2 ≤ n) (room : flatDividingSubwalls_aux_radius p ≤ d)
    (deep : ∀ i, inside (O.a i) (flatDividingSubwalls_aux_radius p))
    (sep : ∀ i j, far (flatDividingSubwalls_aux_radius p) (O.a i) (O.a j) → i = j)
    (free : ∀ i j, ¬ far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z j)) :
    flatDividingSubwalls_aux_readable Γ f p := by
  let e := Fin.castLEEmb num
  let q (i : Fin (p.choose 2) × Bool) := if i.2 then O.z (e i.1) else O.a (e i.1)
  suffices h : Nonempty (flatDividingSubwalls_aux_chords M f ∅ (p.choose 2) 2 (spacing p)) by
    have := O.height (many.trans_le num)
    unfold flatDividingSubwalls_aux_radius at room
    exact h.some.assemble tags (by simp) (by omega)
  refine ⟨⟨q,fun i ↦ range (O.L (e i)).v,?_,?_,by simp,fun i ↦ flatDividingSubwalls_aux_tied _,?_,?_,
    fun _ _ ne ↦ O.dis (e.injective.ne ne),fun _ ↦ O.read _⟩⟩
  · rintro ⟨i,_|_⟩
    · exact deep _
    have a := O.deep (e i)
    change inside (O.z (e i)) (flatDividingSubwalls_aux_radius p)
    unfold inside at *
    omega
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ near
    · exact Prod.ext (e.injective (sep (e i) (e j) (by
        change far _ (O.a (e i)) (O.a (e j)) at near
        unfold far within close flatDividingSubwalls_aux_radius at *; omega))) rfl
    · exact (free (e i) (e j) (by
        change far _ (O.a (e i)) (O.z (e j)) at near
        unfold far within close flatDividingSubwalls_aux_radius at *; omega)).elim
    · exact (free (e j) (e i) (by
        change far _ (O.z (e i)) (O.a (e j)) at near
        unfold far within close flatDividingSubwalls_aux_radius at *; omega)).elim
    exact Prod.ext (e.injective (O.sep (e i) (e j) (by
      change far _ (O.z (e i)) (O.z (e j)) at near
      unfold far within close flatDividingSubwalls_aux_radius at *; omega))) rfl
  · intro i b
    cases b
    · exact ⟨_,mem_range_self _,O.start _⟩
    exact ⟨_,mem_range_self _,O.finish _⟩
  intro i v hv z hz
  right
  rcases O.contacts _ _ hv _ hz with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

private theorem flatDividingSubwalls_aux_along.owners {e : Link r} {R : Path Γ} (a : flatDividingSubwalls_aux_along M e R)
    {v q} (mem : v ∈ range R.v) (own : flatDividingSubwalls_aux_own M v = some q) :
    q ∈ ({lo r e,hi r e} : Set (Site r)) := by
  have h := a.2 v mem
  unfold flatDividingSubwalls_aux_own at own
  generalize flatDividingSubwalls_aux_tags M v = z at h own
  rcases z with _|(i|j) <;> simp only [flatDividingSubwalls_aux_onLink,flatDividingSubwalls_aux_owner,Option.some.injEq,reduceCtorEq] at h own
  · subst q; exact h
  subst j; subst q
  exact .inl rfl

-- Graph Minors XIII (9.2)(7) for contacts on a common subdivided
-- link. Keep both incident sites out of the smaller wall in (7.6).
private theorem flatDividingSubwalls_aux_outlets.link (O : flatDividingSubwalls_aux_outlets M f n d)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (many : 0 < p.choose 2) (num : 2*p.choose 2 ≤ n) (room : flatDividingSubwalls_aux_insetSize p ≤ d)
    (away : ∀ i, ¬ far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z i))
    (e : Link r) (line : ∀ i, flatDividingSubwalls_aux_tags M ((O.L i).v 0) = some (.inr e)) :
    flatDividingSubwalls_aux_readable Γ f p := by
  obtain ⟨R,x,along,rank,read,cut⟩ := O.trace e
  let D : Set (Site r) := {lo r e,hi r e}
  have start (i) : O.a i = lo r e := by
    have h := O.start i
    rw [flatDividingSubwalls_aux_own,line] at h
    exact (Option.some.inj h).symm
  have off (i) (v) (hv : v ∈ D) : ¬ far 6 (O.z i) v := by
    have h := (wallSteps r _ _).mp (show ∃ j, lo r j = lo r e ∧ hi r j = hi r e from ⟨e,rfl,rfl⟩)
    have a := away i
    rw [start] at a
    rcases hv with eq|eq
    · rw [eq]
      unfold far within close flatDividingSubwalls_aux_radius at *
      omega
    rw [mem_singleton_iff.mp eq]
    unfold far within close flatDividingSubwalls_aux_radius at *
    omega
  let C i := (cut i ⟨_,mem_range_self 0,along.1 (line i)⟩).some
  have root (i) : (C i).point = (O.L i).v 0 := by
    have a := (C i).contact
    have h := along.2 _ a
    have mem : (C i).point ∈ range M.nodes := by
      by_contra bad
      rw [(flatDividingSubwalls_aux_tagsNone _).mpr bad] at h
      exact h
    rcases O.only i _ ((C i).sub (C i).start) mem with h|h
    · exact h
    rw [h] at a
    exact (off i _ (along.owners a (O.finish i)) (by unfold far within close; omega)).elim
  have inj : Injective (fun i ↦ x (C i).point) := by
    intro i j eq
    exact O.source ((root i).symm.trans
      ((rank.unique ((rank.mem _).mpr (C i).contact) eq).trans (root j)))
  obtain ⟨y,ord⟩ := flatDividingSubwalls_aux_sortedHits (2*p.choose 2) (by rw [Nat.card_fin]; exact num) _ inj
  have yi : Injective y := fun _ _ eq ↦ ord.injective (congrArg (fun i ↦ x (C i).point) eq)
  let Z i := C (y i)
  have mono : StrictMono fun i ↦ x (Z i).point := ord
  let j (u : Fin (p.choose 2) × Bool) := y (flatDividingSubwalls_aux_double u.1 u.2)
  let S (u : Fin (p.choose 2)) := flatDividingSubwalls_aux_splice (Z (flatDividingSubwalls_aux_double u false)) (Z (flatDividingSubwalls_aux_double u true))
  have large := (flatDividingSubwalls_aux_insetSize.large p).trans room
  suffices ch : Nonempty (flatDividingSubwalls_aux_chords M f D (p.choose 2) 6 (spacing p)) by
    have h := O.height (by omega)
    exact ch.some.assemble tags (by
      have h : D.ncard ≤ 2 := by
        simpa only [ncard_singleton] using ncard_insert_le (lo r e) ({hi r e} : Set (Site r))
      omega) (by omega)
  refine ⟨⟨O.z ∘ j,S,?_,?_,fun i ↦ off (j i),
    fun u ↦ flatDividingSubwalls_aux_splice.connected _ _ rank (mono (flatDividingSubwalls_aux_double.ordered u)).le,?_,?_,
    flatDividingSubwalls_aux_splice.pairs (P := fun i ↦ O.L (y i)) Z mono
      (fun _ _ ne ↦ (O.dis (yi.ne ne)).mono (Z _).sub (Z _).sub),
    fun _ ↦ flatDividingSubwalls_aux_splice.read _ _ read⟩⟩
  · intro i
    have h := O.deep (j i)
    unfold inside at h ⊢
    simp only [comp_apply]
    omega
  · intro i l near
    exact flatDividingSubwalls_aux_double.inj (yi (O.sep (j i) (j l) (by
      simp only [comp_apply] at near
      unfold far within close at near ⊢
      omega)))
  · intro u b
    cases b
    · exact ⟨_,.inl (.inl (Z (flatDividingSubwalls_aux_double u false)).finish),O.finish _⟩
    exact ⟨_,.inr (Z (flatDividingSubwalls_aux_double u true)).finish,O.finish _⟩
  intro u v hv q eq
  have endOf (a : Bool) (h : v ∈ (Z (flatDividingSubwalls_aux_double u a)).tail) : q ∈ D ∨ q = O.z (j (u,a)) := by
    rcases O.contacts _ _ ((Z _).sub h) _ eq with s|s
    · exact .inl (.inl (s.trans (start _)))
    exact .inr s
  rcases hv with (a|mid)|a
  · exact (endOf false a).imp_right (fun h ↦ ⟨false,h⟩)
  · exact .inl (along.owners mid.1 eq)
  exact (endOf true a).imp_right (fun h ↦ ⟨true,h⟩)

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {b k : ℕ}

-- Disjoint short-width rectangles on one side of the wall.
private structure flatDividingSubwalls_aux_ribbon (a : Fin n → Site r) (k b : ℕ) where
  j : Fin k × Bool ↪ Fin n
  boxes : Fin k → Set (Site r)
  tied : ∀ i, BoxGrid.Tied (lo r) (hi r) (boxes i)
  mem : ∀ i y, a (j (i,y)) ∈ boxes i
  shallow : ∀ i v, v ∈ boxes i → ¬ inside v b
  apart : Pairwise (fun i z ↦ Disjoint (boxes i) (boxes z))

private theorem flatDividingSubwalls_aux_ribbon.ofIntervals (a : Fin n → Site r) (x : Site r → ℕ)
    (many : 2*k ≤ n) (inj : Injective (x ∘ a))
    (join : ∀ i j, x (a i) < x (a j) → ∃ S, BoxGrid.Tied (lo r) (hi r) S ∧
      a i ∈ S ∧ a j ∈ S ∧ ∀ v ∈ S, ¬ inside v b ∧ x (a i) ≤ x v ∧ x v ≤ x (a j)) :
    Nonempty (flatDividingSubwalls_aux_ribbon a k b) := by
  obtain ⟨y,ord⟩ := flatDividingSubwalls_aux_sortedHits (2*k) (by rw [Nat.card_fin]; exact many) _ inj
  have yi : Injective y := fun _ _ e ↦ ord.injective (congrArg (x ∘ a) e)
  let j : Fin k × Bool ↪ Fin n :=
    ⟨fun z ↦ y (flatDividingSubwalls_aux_double z.1 z.2),fun _ _ h ↦ flatDividingSubwalls_aux_double.inj (yi h)⟩
  choose S tied l u bounds using fun i ↦
    join (j (i,false)) (j (i,true)) (ord (flatDividingSubwalls_aux_double.ordered i))
  refine ⟨⟨j,S,tied,?_,fun i v h ↦ (bounds i v h).1,?_⟩⟩
  · rintro i (_|_)
    · exact l i
    exact u i
  intro i z ne
  apply Set.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨_,a₁,a₂⟩ := bounds i v hv
  obtain ⟨_,b₁,b₂⟩ := bounds z v hv'
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (ord (flatDividingSubwalls_aux_double.before lt)).not_ge (b₁.trans a₂)
  exact (ord (flatDividingSubwalls_aux_double.before lt)).not_ge (a₁.trans b₂)

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {k p : ℕ} {a : Fin n → Site r}

private theorem flatDividingSubwalls_aux_varies.inj {d w} {x : Fin n → ℕ} (h : flatDividingSubwalls_aux_varies d w x) :
    Injective x := by
  intro i j eq
  by_contra ne
  exact h.1 ne (by unfold close; omega)

private theorem flatDividingSubwalls_aux_ribbon.horizontal (num : 2*k ≤ n)
    (x : flatDividingSubwalls_aux_varies (flatDividingSubwalls_aux_radius p) (2*r) (col ∘ a))
    (y : ∀ i j, Tracks.row (a i) = Tracks.row (a j))
    (off : ∀ i, ¬ inside (a i) (flatDividingSubwalls_aux_radius p)) :
    Nonempty (flatDividingSubwalls_aux_ribbon a k (flatDividingSubwalls_aux_strip p)) := by
  apply flatDividingSubwalls_aux_ribbon.ofIntervals a col num x.inj
  intro i j lt
  obtain ⟨l,_,t,h,_⟩ := (wallPoints r).1 (a i)
  have u := ((wallPoints r).1 (a j)).2.1
  have diff := x.1 (show i ≠ j from fun e ↦ lt.ne (congrArg (col ∘ a) e))
  simp only [comp_apply,close,flatDividingSubwalls_aux_radius] at diff
  have wide : col (a i)+3 ≤ col (a j) := by omega
  refine ⟨_,Perimeter.rectTied r _ _ _ _ l wide u t le_rfl h,
    ⟨le_rfl,lt.le,le_rfl,le_rfl⟩,⟨lt.le,le_rfl,(y i j).le,(y j i).le⟩,?_⟩
  rintro v ⟨l',u',t',h'⟩
  have f := off i
  have d := x.2 i
  simp only [comp_apply] at d
  unfold flatDividingSubwalls_aux_strip inside at *
  exact ⟨by omega,l',u'⟩

private theorem flatDividingSubwalls_aux_ribbon.vertical (num : 2*k ≤ n) (room : 4 ≤ r)
    (x : ∀ i j, col (a i) = col (a j))
    (y : flatDividingSubwalls_aux_varies (flatDividingSubwalls_aux_radius p) r (Tracks.row ∘ a))
    (off : ∀ i, ¬ inside (a i) (flatDividingSubwalls_aux_radius p)) :
    Nonempty (flatDividingSubwalls_aux_ribbon a k (flatDividingSubwalls_aux_strip p)) := by
  apply flatDividingSubwalls_aux_ribbon.ofIntervals a Tracks.row num y.inj
  intro i j lt
  obtain ⟨l,u,t,_,_⟩ := (wallPoints r).1 (a i)
  have h := ((wallPoints r).1 (a j)).2.2.2.1
  have eq := x i j
  let c := max 1 (col (a i)-3)
  have low : 1 ≤ c := le_max_left _ _
  have upper : c+3 ≤ 2*r := by unfold c; omega
  refine ⟨_,Perimeter.rectTied r c (c+3) _ _ low le_rfl upper t lt.le h,
    ⟨by unfold c; omega,by unfold c; omega,le_rfl,lt.le⟩,
    ⟨by unfold c; omega,by unfold c; omega,lt.le,le_rfl⟩,?_⟩
  rintro v ⟨l',u',t',h'⟩
  have f := off i
  have d := y.2 i
  simp only [comp_apply] at d
  unfold flatDividingSubwalls_aux_strip inside at *
  exact ⟨by unfold c at *; omega,t',h'⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {u m d p : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}

-- Pair the outside ends in the strip and send the resulting
-- connectors to the cropped wall. The two ends retained from each
-- pair are the two inside ends in (9.2)(4).
private theorem flatDividingSubwalls_aux_outlets.boundary (O : flatDividingSubwalls_aux_outlets M f n d)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (size : 0 < n) (room : flatDividingSubwalls_aux_insetSize p ≤ d)
    (ribbon : Nonempty (flatDividingSubwalls_aux_ribbon O.a (p.choose 2) (flatDividingSubwalls_aux_strip p))) :
    flatDividingSubwalls_aux_readable Γ f p := by
  obtain ⟨B⟩ := ribbon
  let b := flatDividingSubwalls_aux_strip p
  have wide : 2 ≤ b := by unfold b flatDividingSubwalls_aux_strip; omega
  change b*(spacing p+8) ≤ d at room
  have le : b*(spacing p+1) ≤ d := (Nat.mul_le_mul_left b (by omega : spacing p+1 ≤ spacing p+8)).trans room
  have minDepth : b ≤ d := (Nat.le_mul_of_pos_right b (Nat.succ_pos _)).trans le
  have deep (i) : inside (O.z i) b := by
    have z := O.deep i
    unfold inside at z ⊢
    omega
  let W (i) := flatDividingSubwalls_aux_liftSites M (B.boxes i)
  let Y i y := range (O.L (B.j (i,y))).v
  let S i := (W i ∪ Y i false) ∪ Y i true
  have join (i y) : (O.L (B.j (i,y))).v 0 ∈ W i :=
    ⟨_,B.mem i y,O.start _⟩
  have tied (i) : Tied Γ.tail Γ.head univ (S i) := by
    have w : Tied Γ.tail Γ.head univ (W i) := flatDividingSubwalls_aux_liftSites.tied (B.tied i)
    exact (w.merge (flatDividingSubwalls_aux_tied _) ⟨_,join i false,mem_range_self _⟩).merge
      (flatDividingSubwalls_aux_tied _) ⟨_,.inl (join i true),mem_range_self _⟩
  have cover (i v) (mem : v ∈ S i) : v ∈ W i ∨ ∃ y, v ∈ Y i y := by
    rcases mem with (h|h)|h
    · exact .inl h
    · exact .inr ⟨false,h⟩
    exact .inr ⟨true,h⟩
  have idAt (i v) (mem : v ∈ S i) (q) (eq : flatDividingSubwalls_aux_own M v = some q) :
      q ∈ B.boxes i ∨ ∃ y, q = O.z (B.j (i,y)) := by
    rcases cover i v mem with ⟨l,h,a⟩|⟨y,h⟩
    · exact .inl ((Option.some.inj (a.symm.trans eq)) ▸ h)
    rcases O.contacts _ _ h _ eq with a|z
    · exact .inl (a.symm ▸ B.mem i y)
    exact .inr ⟨y,z⟩
  have common (i j v) (a : v ∈ W i) (h : v ∈ S j) : i = j := by
    obtain ⟨q,hq,e⟩ := a
    rcases idAt _ _ h q e with hb|⟨y,rfl⟩
    · exact Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (B.apart ne) hq hb
    exact (B.shallow _ _ hq (deep _)).elim
  have high : b*(2*spacing p+2) ≤ r := by
    have h := O.height size
    rw [show 2*spacing p+2 = 2*(spacing p+1) by omega,mul_left_comm]
    omega
  refine flatDividingSubwalls_aux_borderChords tags wide high (O.z ∘ B.j) S ?_ ?_ tied ?_ ?_ ?_ ?_
  · intro i
    have h := O.deep (B.j i)
    simp only [comp_apply]
    unfold inside at h ⊢
    omega
  · intro i j near
    apply B.j.injective
    apply O.sep
    simp only [comp_apply] at near
    unfold far within close at near ⊢
    omega
  · rintro i (_|_)
    · exact ⟨_,.inl (.inr (mem_range_self _)),O.finish _⟩
    exact ⟨_,.inr (mem_range_self _),O.finish _⟩
  · exact fun i v mem q eq h ↦ (idAt _ _ mem _ eq).resolve_left (fun z ↦ B.shallow _ _ z h)
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro v a h
    rcases cover _ _ a with l|⟨y,l⟩
    · exact ne (common _ _ _ l h)
    rcases cover _ _ h with k|⟨z,k⟩
    · exact ne (common _ _ _ k a).symm
    exact Set.disjoint_left.mp (O.dis (B.j.injective.ne (fun e ↦ ne (congrArg Prod.fst e)))) l k
  exact fun i ↦ ((flatDividingSubwalls_aux_liftSites.read tags (B.boxes i)).union (O.read _)).union (O.read _)

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {u m d p k : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}

private theorem flatDividingSubwalls_aux_outlets.coincide (O : flatDividingSubwalls_aux_outlets M f n d)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (many : 0 < p.choose 2) (num : 2*p.choose 2 ≤ n) (room : flatDividingSubwalls_aux_insetSize p ≤ d)
    (away : ∀ i, ¬ far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z i))
    (dir : ∀ i j, flatDividingSubwalls_aux_direction (flatDividingSubwalls_aux_tags M ((O.L i).v 0)) =
      flatDividingSubwalls_aux_direction (flatDividingSubwalls_aux_tags M ((O.L j).v 0)))
    (x : ∀ i j, col (O.a i) = col (O.a j)) (y : ∀ i j, Tracks.row (O.a i) = Tracks.row (O.a j)) :
    flatDividingSubwalls_aux_readable Γ f p := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have same (i) : flatDividingSubwalls_aux_tags M ((O.L i).v 0) = flatDividingSubwalls_aux_tags M ((O.L u).v 0) :=
    flatDividingSubwalls_aux_direction.unique _ _ ((O.start i).trans ((congrArg some
      ((wallPoints r).2.2 _ _ (x i u) (y i u))).trans (O.start u).symm)) (dir i u)
  rcases eq : flatDividingSubwalls_aux_tags M ((O.L u).v 0) with _|(q|e)
  · have h := O.start u
    rw [flatDividingSubwalls_aux_own,eq] at h
    contradiction
  · have h := O.source (((flatDividingSubwalls_aux_rootIff q _).mp ((same v).trans eq)).trans ((flatDividingSubwalls_aux_rootIff q _).mp eq).symm)
    exact (show v ≠ u by simp [v,u]) h |>.elim
  exact O.link tags many num room away e (fun i ↦ (same i).trans eq)

private abbrev flatDividingSubwalls_aux_comparisons :=
  flatDividingSubwalls_aux_axisColor × flatDividingSubwalls_aux_axisColor × Option Bool × Bool × Bool

private def flatDividingSubwalls_aux_outlets.compare (O : flatDividingSubwalls_aux_outlets M f n d) (p : ℕ) (i j : Fin n) : flatDividingSubwalls_aux_comparisons :=
  (flatDividingSubwalls_aux_axis (flatDividingSubwalls_aux_radius p) (2*r) (col (O.a i)) (col (O.a j)),
   flatDividingSubwalls_aux_axis (flatDividingSubwalls_aux_radius p) r (Tracks.row (O.a i)) (Tracks.row (O.a j)),
   flatDividingSubwalls_aux_direction (flatDividingSubwalls_aux_tags M ((O.L i).v 0)),
   decide (far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z j)),
   decide (far (flatDividingSubwalls_aux_radius p) (O.a j) (O.z i)))

private theorem flatDividingSubwalls_aux_outlets.classify (A : flatDividingSubwalls_aux_outlets M f (k+1) d)
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (many : 0 < p.choose 2) (num : 2*p.choose 2 ≤ k) (room : flatDividingSubwalls_aux_insetSize p ≤ d)
    (size : 2*flatDividingSubwalls_aux_radius p+2 < k)
    (away : ∀ i, ¬ far (flatDividingSubwalls_aux_radius p) (A.a i) (A.z i))
    (hom : flatDividingSubwalls_aux_steady (A.compare p)) :
    flatDividingSubwalls_aux_readable Γ f p := by
  let E : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
  let O := A.pull E
  have gap := (flatDividingSubwalls_aux_insetSize.large p).trans room
  have high := O.height (by omega)
  have x : (∀ i j, col (O.a i) = col (O.a j)) ∨
      flatDividingSubwalls_aux_varies (flatDividingSubwalls_aux_radius p) (2*r) (col ∘ O.a) :=
    flatDividingSubwalls_aux_axis.thin (fun i ↦ col (A.a i)) size
      (fun i ↦ ((wallPoints r).1 _).2.1) (hom.map Prod.fst)
  have y : (∀ i j, Tracks.row (O.a i) = Tracks.row (O.a j)) ∨
      flatDividingSubwalls_aux_varies (flatDividingSubwalls_aux_radius p) r (Tracks.row ∘ O.a) :=
    flatDividingSubwalls_aux_axis.thin (fun i ↦ Tracks.row (A.a i)) size
      (fun i ↦ ((wallPoints r).1 _).2.2.2.1) (hom.map (fun v ↦ v.2.1))
  have dir (i j) : flatDividingSubwalls_aux_direction (flatDividingSubwalls_aux_tags M ((O.L i).v 0)) =
      flatDividingSubwalls_aux_direction (flatDividingSubwalls_aux_tags M ((O.L j).v 0)) := by
    obtain ⟨c,h⟩ := hom.map (fun v ↦ v.2.2.1)
    exact (h _ _ (Fin.castSucc_lt_last i)).trans (h _ _ (Fin.castSucc_lt_last j)).symm
  by_cases sep : ∀ i j, far (flatDividingSubwalls_aux_radius p) (O.a i) (O.a j) → i = j
  · by_cases deep : ∀ i, inside (O.a i) (flatDividingSubwalls_aux_radius p)
    · have le : 2*flatDividingSubwalls_aux_radius p ≤ d := by unfold flatDividingSubwalls_aux_radius; omega
      have free := flatDividingSubwalls_aux_crossFree A.a A.z (by omega) away (fun i j near ↦ A.sep _ _
        (by unfold far within close at near ⊢; omega)) (hom.map (fun v ↦ v.2.2.2.1))
        (hom.map (fun v ↦ v.2.2.2.2))
      exact O.distant tags many (by omega) (by omega) deep sep (fun i j ↦ free (E i) (E j))
    obtain ⟨v,bad⟩ := not_forall.mp deep
    have off (i) : ¬ inside (O.a i) (flatDividingSubwalls_aux_radius p) := by
      intro h
      apply bad
      rcases x with x|x <;> rcases y with y|y
      · unfold inside at *
        rw [x v i,y v i]
        exact h
      · exact ⟨by rw [x v i]; exact h.1,by rw [x v i]; exact h.2.1,y.2 v⟩
      · refine ⟨(x.2 v).1,(x.2 v).2,?_⟩
        rw [y v i]; exact h.2.2
      exact ⟨(x.2 v).1,(x.2 v).2,y.2 v⟩
    rcases x with x|x <;> rcases y with y|y
    · exact O.coincide tags many num room (fun i ↦ away (E i)) dir x y
    · exact O.boundary tags (by omega) room (flatDividingSubwalls_aux_ribbon.vertical num (by omega) x y off)
    · exact O.boundary tags (by omega) room (flatDividingSubwalls_aux_ribbon.horizontal num x y off)
    exact (bad ⟨(x.2 v).1,(x.2 v).2,y.2 v⟩).elim
  push Not at sep
  obtain ⟨i,j,near,ne⟩ := sep
  exact O.coincide tags many num room (fun i ↦ away (E i)) dir
    (x.resolve_right fun h ↦ h.1 ne near.1) (y.resolve_right fun h ↦ h.1 ne near.2)

private theorem flatDividingSubwalls_aux_outlets.long (p : ℕ) (many : 0 < p.choose 2) :
    ∃ n, ∀ {r u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
      {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}
      (O : flatDividingSubwalls_aux_outlets M f n (flatDividingSubwalls_aux_insetSize p)),
      (∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y) →
      (∀ i, ¬ far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z i)) → flatDividingSubwalls_aux_readable Γ f p := by
  let k := 2*p.choose 2 + 2*flatDividingSubwalls_aux_radius p + 3
  obtain ⟨n,pick⟩ := flatDividingSubwalls_aux_selectColors flatDividingSubwalls_aux_comparisons (k+1)
  refine ⟨n,?_⟩
  intro r u m Γ M J f O tags away
  obtain ⟨e,hom⟩ := pick (O.compare p)
  exact (O.pull e).classify tags many (by unfold k; omega) le_rfl (by unfold k; omega)
    (fun i ↦ away (e i)) hom

end

section

open Set Shared Shared.WallGraph Shared.Tracks

variable {p t c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_enoughLong (p n : ℕ) :=
  ∀ {r u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    {M : WallGraph.Drawing Γ.tail Γ.head univ r} {J : Type} {f : Fin u → J}
    (O : flatDividingSubwalls_aux_outlets M f n (flatDividingSubwalls_aux_insetSize p)),
    (∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y) →
    (∀ i, ¬ far (flatDividingSubwalls_aux_radius p) (O.a i) (O.z i)) → flatDividingSubwalls_aux_readable Γ f p

-- Graph Minors XIII (9.2)(5),(7),(8). Each scan uses at most
-- one column per fixed link or selected path, besides the columns
-- for their pairwise intersections. All of these counts are fixed.
set_option maxHeartbeats 1000000 in
private theorem flatDividingSubwalls_aux_registers.long (R : flatDividingSubwalls_aux_registers c d P X) (enough : flatDividingSubwalls_aux_enoughLong p n)
    (T : Fin n → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G)
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (T j))
    (dis : ∀ i w, P i w → Pairwise (fun j z ↦ Disjoint (range (T j i).v) (range (T z i).v)))
    (ends : ∀ i w, P i w → flatDividingSubwalls_aux_leaves i.H (flatDividingSubwalls_aux_insetSize p)
      (fun j ↦ {(T j i).v (Fin.last _)}))
    (paths : ∀ i w, P i w → ∀ j, (T j i).v 0 ∈ i.H.vertices ∧
      (T j i).internal ⊆ i.H.verticesᶜ ∧
      flatDividingSubwalls_aux_gap i.H (flatDividingSubwalls_aux_radius p) ((T j i).v 0) ((T j i).v (Fin.last _))) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  obtain ⟨_,_,Q,run,a,keep,lines⟩ := R.linkRanks Finset.univ
  choose L cols ok using fun e ↦ lines e (Finset.mem_univ _)
  let U := Sum.elim T L
  let rank j (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_pathRank (U j i)
  have indexed (j) : flatDividingSubwalls_aux_indexed Q (U j) := by
    cases j with
    | inl j => exact (key j).pull keep
    | inr e => exact cols e
  apply run.seq
  apply a.ordered R.M (fun k ↦ (R.tags k).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩)) rank indexed
  intro i w q J f tags known
  let I := R.idx i
  have b := ends i w (keep i w q)
  have path := paths i w (keep i w q)
  choose x first using fun j ↦ I.locate (path j).1
  choose z last using fun j ↦ I.locate (b.onWall j (mem_singleton _))
  have order j : flatDividingSubwalls_aux_rankedArm (U j i) (rank j i) := flatDividingSubwalls_aux_pathRank.ranked _
  have read j : flatDividingSubwalls_aux_respects f (range (U j i).v) :=
    fun u v eq mem ↦ ((order j).mem _).mp (known.onArm j _ _ eq (((order j).mem _).mpr mem))
  let O : flatDividingSubwalls_aux_outlets (R.M i) f n (flatDividingSubwalls_aux_insetSize p) := {
    L := fun j ↦ T j i
    a := x
    z := z
    start := first
    finish := last
    only := by
      intro j v mem wall
      by_contra miss
      exact (path j).2.1 ⟨mem,miss⟩ ((flatDividingSubwalls_aux_ranges I).1.subset wall)
    dis := dis i w (keep _ _ q)
    read := fun j ↦ read (.inl j)
    deep := by
      intro j
      have h := b.deep j _ (mem_singleton _) _ (I.ownerOf (last j))
      rw [I.coords] at h
      exact h
    sep := by
      intro j k near
      by_contra ne
      have h := b.gap ne _ (mem_singleton _) _ (mem_singleton _) _ _
        (I.ownerOf (last j)) (I.ownerOf (last k))
      rw [wallDist,I.coords,I.coords] at h
      unfold Nat.dist at h
      unfold far within close at near
      omega
    trace := by
      intro e
      exact ⟨L e i,rank (.inr e) i,ok e i w q,order (.inr e),read (.inr e),
        fun j hit ↦ known.cut (j := .inl j) (k := .inr e) (order (.inl j)) (order (.inr e)) hit⟩ }
  apply enough O tags
  intro j near
  have h := (path j).2.2 _ _ (I.ownerOf (first j)) (I.ownerOf (last j))
  rw [wallDist,I.coords,I.coords] at h
  unfold Nat.dist at h
  change far _ (x j) (z j) at near
  unfold far within close at near
  omega

end

section

open Set Shared

variable {p δ : ℕ}

-- Enlarge each sampled subwall within its own square as in
-- Graph Minors XIII (9.2)(6). The extra five sites leave the
-- four-site margin of the crossing test even at a link interior.
private def flatDividingSubwalls_aux_zoneBox (s : flatDividingSubwalls_aux_sheet r h p n δ) (j : Fin n) (e : Fin p × Fin p)
    (q : ℕ × ℕ) :=
  s.x e.2+5 ≤ q.1 ∧ q.1+5 ≤ s.x e.2+s.side ∧
    s.y j e.1+5 ≤ q.2 ∧ q.2+5 ≤ s.y j e.1+s.side

private def flatDividingSubwalls_aux_zone (s : flatDividingSubwalls_aux_sheet r h p n δ) (j : Fin n) (e : Fin p × Fin p)
    (i : flatDividingSubwalls_aux_inp r) := {v | ∃ q, i.H.owns q v ∧ flatDividingSubwalls_aux_zoneBox s j e q.val}

private def flatDividingSubwalls_aux_beyond (s : flatDividingSubwalls_aux_sheet r h p n δ) (j : Fin n) (e : Fin p × Fin p)
    (i : flatDividingSubwalls_aux_inp r) := i.H.vertices \ flatDividingSubwalls_aux_zone s j e i

private theorem flatDividingSubwalls_aux_sheet.margin (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Fin p × Fin p)
    {v} (hv : v ∈ (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i).vertices) (q : Point (r+1)) (hq : i.H.owns q v) :
    s.x e.2+δ+5 ≤ q.val.1 ∧ q.val.1+δ+5 ≤ s.x e.2+s.side ∧
    s.y j e.1+δ+5 ≤ q.val.2 ∧ q.val.2+δ+5 ≤ s.y j e.1+s.side := by
  obtain ⟨u,eq⟩ : ∃ u, q = (s.maps j e).val u := by
    rcases hv with ⟨u,rfl⟩|path
    · exact ⟨u,regularSquare_aux_owners i.H hq (.inl rfl)⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp path
    exact ⟨a.val.val.1,regularSquare_aux_owners i.H hq
      (.inr ⟨flatDividingSubwalls_aux_routeMap i.H i.full.2.2 (s.maps j e) a.val,rfl,ha⟩)⟩
  rw [eq,s.coords]
  obtain ⟨a,b,c,d,_⟩ := u.property
  have fit := (s.arrays j).fits e.1 e.2
  have bx := fit.bigX
  have by' := fit.bigY
  dsimp only
  omega

private theorem flatDividingSubwalls_aux_sheet.enclosed (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Fin p × Fin p) :
    (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i).vertices ⊆ flatDividingSubwalls_aux_zone s j e i := by
  intro v hv
  obtain ⟨q,hq,_⟩ := s.location hh i j e hv
  have := s.margin hh i j e hv q hq
  exact ⟨q,hq,by unfold flatDividingSubwalls_aux_zoneBox; omega⟩

private theorem flatDividingSubwalls_aux_sheet.zones (s : flatDividingSubwalls_aux_sheet r h p n δ) (i : flatDividingSubwalls_aux_inp r)
    {j k : Fin n} {e a : Fin p × Fin p} (ne : (j,e) ≠ (k,a)) :
    Disjoint (flatDividingSubwalls_aux_zone s j e i) (flatDividingSubwalls_aux_zone s k a i) := by
  apply disjoint_left.mpr
  rintro v ⟨q,hq,b⟩ ⟨u,hu,c⟩
  obtain rfl := regularSquare_aux_owners i.H hq hu
  unfold flatDividingSubwalls_aux_zoneBox at b c
  rcases lt_trichotomy j k with h|rfl|h
  · have := s.separate j k h e.1 a.1
    omega
  · apply ne
    exact Prod.ext rfl (Prod.ext
      (flatDividingSubwalls_aux_directSameLine (s.arrays j).vertical (i := e.1) (j := a.1)
        (d := 0) (u := q.val.2) (v := q.val.2)
        (by omega) (by omega) (by omega) (by omega) (by unfold Shared.Tracks.close; omega))
      (flatDividingSubwalls_aux_directSameLine (s.arrays j).horizontal (i := e.2) (j := a.2)
        (d := 0) (u := q.val.1) (v := q.val.1)
        (by omega) (by omega) (by omega) (by omega) (by unfold Shared.Tracks.close; omega)))
  have := s.separate k j h a.1 e.1
  omega

private theorem flatDividingSubwalls_aux_sheet.longGap (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Fin p × Fin p) (le : flatDividingSubwalls_aux_radius p ≤ δ)
    {x y} (hx : x ∈ flatDividingSubwalls_aux_beyond s j e i) (hy : y ∈ flatDividingSubwalls_aux_insiders hh (s.maps j e) i) :
    flatDividingSubwalls_aux_gap i.H (flatDividingSubwalls_aux_radius p) x y := by
  intro a b ha hb
  have := s.margin hh i j e hy.1 b hb
  by_contra bad
  refine hx.2 ⟨a,ha,?_⟩
  unfold wallDist Nat.dist at bad
  unfold flatDividingSubwalls_aux_zoneBox
  omega

end

section

open Set Shared Shared.WallGraph

variable {p δ c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_remote (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p) (i : flatDividingSubwalls_aux_inp r) :=
  flatDividingSubwalls_aux_joinable i.G i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
    (flatDividingSubwalls_aux_insiders hh (s.maps j e) i) (flatDividingSubwalls_aux_beyond s j e i)

private theorem flatDividingSubwalls_aux_registers.beyond (R : flatDividingSubwalls_aux_registers c d P X) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (j : Fin n) (e : Requests p) : flatDividingSubwalls_aux_maskKey P .vertices (flatDividingSubwalls_aux_beyond s j e) := by
  let A (z : flatDividingSubwalls_aux_tag (r+1)) := ∃ q, flatDividingSubwalls_aux_owner z = some q ∧ flatDividingSubwalls_aux_zoneBox s j e (flatDividingSubwalls_aux_xy (some q))
  apply (flatDividingSubwalls_aux_pred.and R.host (flatDividingSubwalls_aux_pred.neg (flatDividingSubwalls_aux_pred.table R.tags A))).congr
  rintro ⟨i,v⟩
  refine and_congr_right fun hv ↦ not_congr ?_
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨_,(R.idx i).ownerOf hq,by rw [(R.idx i).coords]; exact h⟩
  rintro ⟨q,hq,h⟩
  obtain ⟨z,hz⟩ := (R.idx i).locate hv
  obtain rfl := regularSquare_aux_owners i.H hq ((R.idx i).ownerOf hz)
  rw [(R.idx i).coords] at h
  exact ⟨z,hz,h⟩

private theorem flatDividingSubwalls_aux_registers.remote (R : flatDividingSubwalls_aux_registers c d P X) (hh : 2 ≤ h)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (j : Fin n) (e : Requests p) :
    flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_remote hh s X j e) := by
  obtain ⟨_,_,Q,run,a,keep,edges⟩ := R.offWall
  obtain ⟨Z⟩ := R.limit a keep
  exact (a.joinable (S := fun i ↦ i.H.verticesᶜ) edges (flatDividingSubwalls_aux_pred.neg Z.host)
    (Z.endMasks hh (s.maps j e)).1 (Z.beyond s j e)).prepend run.schedule keep

end

section

open Set Shared Shared.WallGraph

variable {p t δ c d k l m N : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Graph Minors XIII (9.2), using the enlarged squares for the
-- outside sets. All other sampled inside sets remain outside.
private theorem flatDividingSubwalls_aux_registers.remoteStar (R : flatDividingSubwalls_aux_registers c d P X)
    (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p N δ)
    (many : 0 < p.choose 2) (enough : flatDividingSubwalls_aux_enoughLong p n)
    (wide : flatDividingSubwalls_aux_radius p ≤ m) (pos : 0 < l)
    (space : m ≤ δ) (depth : flatDividingSubwalls_aux_insetSize p ≤ δ)
    (large : flatDividingSubwalls_aux_demand p l n ≤ k)
    (f : Fin N → Requests p) (e : Fin k ↪ Fin N)
    (out : ∀ i w, P i w → ∀ j, flatDividingSubwalls_aux_remote hh s X (e j) (f (e j)) i)
    (star : ∀ {a b Q}, flatDividingSubwalls_aux_archive (r := r) a b Q → (∀ i w, Q i w → P i w) →
      flatDividingSubwalls_aux_saved l m Q (flatDividingSubwalls_aux_allowed X) → flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let g := flatDividingSubwalls_aux_samples s f ∘ e
  let B (j : Fin k) := flatDividingSubwalls_aux_insiders hh (g j)
  let Y (j : Fin k) := flatDividingSubwalls_aux_beyond s (e j) (f (e j))
  obtain ⟨_,_,Q,run,a,prev,edges⟩ := R.offWall
  obtain ⟨Z⟩ := R.limit a prev
  have leaves (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_leaves i.H m (fun j ↦ B j i) := (s.leaves hh i f space).pull e
  apply run.schedule.seq
  apply Z.reduceArms (A := flatDividingSubwalls_aux_allowed X) (B := B) (Y := Y) many wide pos (n := n)
    large edges (fun j ↦ (Z.endMasks hh (g j)).1) (fun j ↦ Z.beyond s _ _)
    (fun i _ _ ↦ leaves i)
  · exact fun j i _ _ ↦ Set.disjoint_left.mpr fun _ y x ↦ y.2 (s.enclosed hh i _ _ x.1)
  · intro i _ _ j z ne v hv
    exact ⟨(leaves i).onWall j hv,Set.disjoint_left.mp
      (s.zones i (j := e j) (k := e z) (e := f (e j)) (a := f (e z))
        (fun eq ↦ ne (e.injective (congrArg Prod.fst eq)))) (s.enclosed hh i _ _ hv.1)⟩
  · exact fun _ _ _ _ _ h ↦ h.1
  · exact fun j i w q ↦ out i w (prev _ _ q) j
  · exact fun bank keep S ↦ star bank (fun _ _ q ↦ prev _ _ (keep _ _ q)) S
  intro a b T U _ F L key dis ok
  apply U.long enough L key dis
  · intro i w q
    have H := (s.leaves hh i f depth).pull (F.trans e)
    have sub (j) : {(L j i).v (Fin.last _)} ⊆ B (F j) i :=
      singleton_subset_iff.mpr (ok j i w q).finish
    exact ⟨fun j ↦ (sub j).trans (H.onWall j),
      fun _ _ ne _ x _ y ↦ H.gap ne _ (sub _ x) _ (sub _ y),
      fun j v hv ↦ H.deep j v (sub j hv)⟩
  intro i w q j
  have path := ok j i w q
  exact ⟨path.start.1,path.inner,s.longGap hh i _ _ (wide.trans space) path.start path.finish⟩

end

section

open Set Shared Shared.WallGraph

variable {p δ : ℕ} {hh : 2 ≤ h} {s : flatDividingSubwalls_aux_sheet r h p n δ}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} {i : flatDividingSubwalls_aux_inp r} {j : Fin n} {e : Requests p}

-- A square supplies either a cross in a dividing compass or a
-- path that escapes the translate but cannot escape the square.
private def flatDividingSubwalls_aux_shortPass (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p)
    (i : flatDividingSubwalls_aux_inp r) (L : Path i.G) :=
  flatDividingSubwalls_aux_passage i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
    (flatDividingSubwalls_aux_outsiders hh (s.maps j e) i) (flatDividingSubwalls_aux_insiders hh (s.maps j e) i) L

private def flatDividingSubwalls_aux_cellData (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p)
    (i : flatDividingSubwalls_aux_inp r) (S T : Set (Fin i.u)) :=
  let W := flatDividingSubwalls_aux_wallAt hh (s.maps j e) i
  (dividing i.H W (flatDividingSubwalls_aux_allowed X i) ∧ flatDividingSubwalls_aux_pathSets W (flatDividingSubwalls_aux_allowed X i) S T) ∨
    (¬ flatDividingSubwalls_aux_remote hh s X j e i ∧ ∃ L : Path i.G, flatDividingSubwalls_aux_shortPass hh s X j e i L ∧
      S = range L.v ∧ T = ∅)

private theorem flatDividingSubwalls_aux_shortPass.inside {L : Path i.G}
    (path : flatDividingSubwalls_aux_shortPass hh s X j e i L) (locality : ¬ flatDividingSubwalls_aux_remote hh s X j e i) :
    L.v 0 ∈ flatDividingSubwalls_aux_zone s j e i := by
  by_contra miss
  have a : flatDividingSubwalls_aux_passage i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
      (flatDividingSubwalls_aux_beyond s j e i) (flatDividingSubwalls_aux_insiders hh (s.maps j e) i) L :=
    ⟨⟨path.start.1,miss⟩,path.finish,path.inner,path.edges⟩
  exact locality a.joinable.symm

-- The two properties of (9.5) used in (9.1) hold for the
-- truncated excursions as well as for the dividing compasses.
private structure flatDividingSubwalls_aux_confined (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p)
    (i : flatDividingSubwalls_aux_inp r) (S : Set (Fin i.u)) : Prop where
  paths : ∀ v ∈ S, v ∈ flatDividingSubwalls_aux_zone s j e i ∨
    (v ∉ i.H.vertices ∧ ∃ u ∈ flatDividingSubwalls_aux_insiders hh (s.maps j e) i,
      i.G.reaches (insert u i.H.verticesᶜ) (flatDividingSubwalls_aux_allowed X i \ i.H.steps) u v)
  stop : ∀ u ∈ flatDividingSubwalls_aux_insiders hh (s.maps j e) i, ∀ v ∈ flatDividingSubwalls_aux_beyond s j e i,
    i.G.reaches (insert u (insert v i.H.verticesᶜ)) (flatDividingSubwalls_aux_allowed X i \ i.H.steps) u v → False

private theorem flatDividingSubwalls_aux_cellData.confined {S T : Set (Fin i.u)}
    (data : flatDividingSubwalls_aux_cellData hh s X j e i S T) (he : Even h) :
    flatDividingSubwalls_aux_confined hh s X j e i (S ∪ T) := by
  rcases data with ⟨div,c,L,R,cross,rfl,rfl⟩|⟨locality,L,path,rfl,rfl⟩
  · have sub := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he (s.maps j e)
    refine ⟨fun v hv ↦ (flatDividingSubwalls_aux_excursion sub div (cross.2.2.2.2.1 hv)).imp_left
      (fun h ↦ s.enclosed hh i j e h),?_⟩
    exact fun u hu v hv ↦ flatDividingSubwalls_aux_block div hu ⟨hv.1,fun mem ↦ hv.2 (s.enclosed hh i j e mem)⟩
  constructor
  · rw [union_empty]
    rintro v ⟨a,rfl⟩
    by_cases first : L.v a = L.v 0
    · exact .inl (first.symm ▸ path.inside locality)
    by_cases last : L.v a = L.v (Fin.last _)
    · exact .inl (last.symm ▸ s.enclosed hh i j e path.finish.1)
    have off := path.inner (show L.v a ∈ L.internal from
      ⟨mem_range_self _,fun h ↦ h.elim first last⟩)
    have back : flatDividingSubwalls_aux_passage i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
        (flatDividingSubwalls_aux_outsiders hh (s.maps j e) i) {L.v (Fin.last _)} L :=
      ⟨path.start,rfl,path.inner,path.edges⟩
    exact .inr ⟨off,_,path.finish,flatDividingSubwalls_aux_widen (by simp) (back.backwards a (.inl off))⟩
  intro u hu v hv reach
  apply locality
  refine ⟨u,hu,v,hv,flatDividingSubwalls_aux_widen ?_ reach⟩
  rintro _ (rfl|rfl|off)
  · exact .inl (.inr hu)
  · exact .inr hv
  exact .inl (.inl off)

private theorem flatDividingSubwalls_aux_confined.disjoint {S T : Set (Fin i.u)} {a : Requests p}
    (A : flatDividingSubwalls_aux_confined hh s X j e i S) (B : flatDividingSubwalls_aux_confined hh s X j a i T) (ne : e ≠ a) :
    Disjoint S T := by
  have sep := s.zones i (j := j) (k := j) (e := e) (a := a) (fun h ↦ ne (Prod.mk.inj h).2)
  have wall {k : Requests p} {v} (mem : v ∈ flatDividingSubwalls_aux_zone s j k i) : v ∈ i.H.vertices := by
    obtain ⟨q,h,_⟩ := mem
    rcases h with rfl|⟨l,_,hit⟩
    · exact .inl ⟨_,rfl⟩
    exact .inr (mem_iUnion.mpr ⟨l,hit⟩)
  apply Set.disjoint_left.mpr
  intro v x y
  rcases A.paths v x with left|⟨off,u,hu,reach⟩
  · rcases B.paths v y with right|⟨off,_⟩
    · exact Set.disjoint_left.mp sep left right
    exact off (wall left)
  rcases B.paths v y with right|⟨_,w,hw,back⟩
  · exact off (wall right)
  have near := s.enclosed hh i j a hw.1
  exact A.stop u hu w ⟨wall near,fun h ↦ Set.disjoint_left.mp sep h near⟩
    (deepDiskOrApexGrid_aux_then (flatDividingSubwalls_aux_widen (insert_subset_insert (subset_insert _ _)) reach)
      (deepDiskOrApexGrid_aux_rev (flatDividingSubwalls_aux_widen (subset_insert _ _) back)))

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site lo hi)

variable {J : Type} {f : U → J}

private theorem flatDividingSubwalls_aux_respects.pad {M : WallGraph.Drawing G.tail G.head univ r}
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (S : Set (Site r)) : flatDividingSubwalls_aux_respects f (WallGraph.pad M S) :=
  flatDividingSubwalls_aux_respects.marked tags (· ∈ S) (fun k ↦ lo r k ∈ S ∨ hi r k ∈ S)

-- Graph Minors XIII (9.1). Keep the actual path and the two sets of
-- incident wall segments in the strand, so that their union is readable.
private theorem flatDividingSubwalls_aux_carryWings {M : WallGraph.Drawing G.tail G.head univ r}
    {F S T : Set (Site r)} {m n : Mark M.d} {v z : Site r}
    {P Q : Site r → Prop} {g : Site r → ℕ} {l u : ℕ} {A : Set U}
    (av : anchorAt M m v) (az : anchorAt M n z) (tied : Tied G.tail G.head univ A)
    (jm : M.nodes m ∈ A) (jn : M.nodes n ∈ A)
    (only : ∀ k, M.nodes k ∈ A → M.nodes k = M.nodes m ∨ M.nodes k = M.nodes n)
    (dis : Disjoint F (S ∪ T)) (wings : Wings S T P g l u v z)
    (relax : ∀ x y, far 1 x y → P y → Q x) :
    Disjoint (cloth M F) (A ∪ pad M S ∪ pad M T) ∧
      Strand M A Q g l u (A ∪ pad M S ∪ pad M T) := by
  have atM (D) (h : v ∈ D) : M.nodes m ∈ pad M D :=
    ((anchorRead _ _ _ _ M m).2 D).2.mpr ⟨v,av,h⟩
  have atN (D) (h : z ∈ D) : M.nodes n ∈ pad M D :=
    ((anchorRead _ _ _ _ M n).2 D).2.mpr ⟨z,az,h⟩
  have meet : (A ∩ pad M S).Nonempty ∧ (A ∩ pad M T).Nonempty := by
    rcases wings.holds with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨⟨_,jm,atM S a⟩,⟨_,jn,atN T b⟩⟩
    exact ⟨⟨_,jn,atN S b⟩,⟨_,jm,atM T a⟩⟩
  let K := A ∪ pad M S ∪ pad M T
  have covered (k) (hk : M.nodes k ∈ K) : M.nodes k ∈ pad M (S ∪ T) := by
    rw [((anchorRead _ _ _ _ M k).2 _).2]
    rcases hk with (a|b)|c
    · rcases only k a with hm|hn
      · rw [M.vertices hm]
        exact ⟨v,av,wings.holds.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)⟩
      rw [M.vertices hn]
      exact ⟨z,az,wings.holds.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2)⟩
    · obtain ⟨x,hx,h⟩ := ((anchorRead _ _ _ _ M k).2 S).2.mp b
      exact ⟨x,hx,.inl h⟩
    obtain ⟨x,hx,h⟩ := ((anchorRead _ _ _ _ M k).2 T).2.mp c
    exact ⟨x,hx,.inr h⟩
  have ends (a) (hit : ∃ x ∈ S ∪ T, g x = a) :
      ∃ x, g x = a ∧ M.nodes (.inl x) ∈ K := by
    obtain ⟨x,hx,eq⟩ := hit
    exact ⟨x,eq,hx.elim (fun h ↦ .inl (.inr ⟨.inl x,h,rfl⟩)) (fun h ↦ .inr ⟨.inl x,h,rfl⟩)⟩
  refine ⟨?_,?_,?_,?_,ends _ wings.start,ends _ wings.finish⟩
  · apply Set.disjoint_left.mpr
    intro x h k
    obtain ⟨y,rfl⟩ := Set.image_subset_range _ _ h
    exact Set.disjoint_left.mp (noTouch _ _ _ _ M F _ dis) h (covered y k)
  · obtain ⟨x,hx,hy⟩ := meet.2
    exact (tied.merge (clothTied _ _ _ _ M S wings.first).2 meet.1).merge
      (clothTied _ _ _ _ M T wings.last).2 ⟨x,.inl hx,hy⟩
  · rintro _ ((a|b)|c)
    · exact .inr a
    · exact .inl (Set.image_subset_range _ _ b)
    exact .inl (Set.image_subset_range _ _ c)
  intro k hk
  obtain ⟨x,hx,h⟩ := ((anchorRead _ _ _ _ M k).2 _).2.mp (covered k hk)
  exact relax _ _ ((anchorRead _ _ _ _ M k).1 x hx) (wings.within x h)

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site lo hi)

variable {J : Type} {p δ : ℕ}

private theorem flatDividingSubwalls_aux_carryBar (M : WallGraph.Drawing G.tail G.head univ r) (A : Set U)
    {F : Set (Site r)} {P Q : Site r → Prop} {g : Site r → ℕ} {l u : ℕ}
    (bar : Bar F P g l u) (relax : ∀ v, P v → Q v) :
    Strand M A Q g l u (cloth M F) := by
  obtain ⟨x,hx,left⟩ := bar.start
  obtain ⟨y,hy,right⟩ := bar.finish
  refine ⟨(clothTied _ _ _ _ M F bar.tied).1,
    fun _ h ↦ .inl (Set.image_subset_range _ _ h),?_,
    ⟨x,left,.inl x,hx,rfl⟩,⟨y,right,.inl y,hy,rfl⟩⟩
  intro k hk
  have own : anchorAt M k (owner M.d k) := by
    cases k with
    | inl v => exact rfl
    | inr e => exact Or.inl rfl
  exact relax _ (bar.within _ (((anchorRead _ _ _ _ M k).2 F).1.mp hk _ own))

-- In (9.1) a short excursion can replace a cross. Its end outside
-- the translate is still at least four rows and columns from the
-- boundary, even when the end lies on a subdivided edge.
set_option maxHeartbeats 1200000 in
private theorem flatDividingSubwalls_aux_sheet.shortCell (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (hh : 2 ≤ h) (he : Even h) (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Requests p)
    {M : WallGraph.Drawing i.G.tail i.G.head univ (r+1)} (idx : flatDividingSubwalls_aux_index i.H M)
    {f : Fin i.u → J} (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} {L : Path i.G}
    (locality : ¬ flatDividingSubwalls_aux_remote hh s X j e i) (path : flatDividingSubwalls_aux_shortPass hh s X j e i L)
    (readable : flatDividingSubwalls_aux_respects f (range L.v)) :
    ∃ A B F, Cell M (range L.v) (s.x e.2) (s.y j e.1) s.side A B F ∧
      flatDividingSubwalls_aux_respects f A ∧ flatDividingSubwalls_aux_respects f B ∧ flatDividingSubwalls_aux_respects f F := by
  let W := flatDividingSubwalls_aux_wallAt hh (s.maps j e) i
  have sub : subwall i.H W := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he _
  have fit := (s.arrays j).fits e.1 e.2
  have bx := fit.bigX
  have by' := fit.bigY
  have rx := fit.right
  have ry := fit.bottom
  have room := s.room
  have extraX : s.x e.2+s.side+4 < 2*(r+1) := by
    have := (s.arrays j).coverX e.2
    omega
  have extraY : s.y j e.1+s.side+4 < r+1 := by
    have := (s.arrays j).coverY e.1
    omega
  obtain ⟨R,align⟩ := flatDividingSubwalls_aux_shortTranslate _ _ _ _ M (h+1)
    (s.x e.2+8+δ) (s.y j e.1+8+δ) fit.high fit.odd
    (by omega) (by omega) (by omega) (by omega) fit.parity
  obtain ⟨nodes,rim,_⟩ := flatDividingSubwalls_aux_copyAt idx he align sub
    (fun q ↦ ⟨(s.maps j e).val q,s.coords j e q,rfl⟩)
  obtain ⟨m,hm⟩ := (flatDividingSubwalls_aux_ranges idx).1.symm.subset (flatDividingSubwalls_aux_incl sub path.finish.1)
  obtain ⟨a,ha⟩ := (flatDividingSubwalls_aux_ranges idx).1.symm.subset path.start.1
  have inside : M.nodes m ∈ WallGraph.core R := by
    rw [WallGraph.core,nodes,rim,hm]
    exact path.finish
  have outside : M.nodes a ∉ range R.nodes := by
    rw [nodes,ha]
    exact path.start.2
  have first := flatDividingSubwalls_aux_shortCoreAnchors _ _ _ _ _ _ _ M R fit.high fit.odd align inside
  obtain ⟨v,av,hv⟩ := ((anchorRead _ _ _ _ M m).2 _).2.mp first
  rw [flatDividingSubwalls_aux_shortTestRange _ _ _ _ _ _ _ M R fit.high fit.odd align,
    ((anchorRead _ _ _ _ M a).2 _).1] at outside
  push Not at outside
  obtain ⟨z,az,off⟩ := outside
  have mid : WallGraph.middle (s.x e.2) (s.y j e.1) s.side z := by
    obtain ⟨q,hq,box⟩ := path.inside locality
    have eq := regularSquare_aux_owners i.H hq (idx.ownerOf
      (show flatDividingSubwalls_aux_own M (L.v 0) = some (owner M.d a) by rw [← ha,flatDividingSubwalls_aux_ownAt]))
    rw [eq,idx.coords] at box
    have near := (anchorRead _ _ _ _ M a).1 z az
    unfold Tracks.far within close at near
    unfold flatDividingSubwalls_aux_zoneBox at box
    dsimp only at box
    unfold WallGraph.middle
    omega
  have only (k) (hk : M.nodes k ∈ range L.v) :
      M.nodes k = M.nodes m ∨ M.nodes k = M.nodes a := by
    rw [hm,ha]
    by_contra miss
    exact path.inner (show M.nodes k ∈ L.internal from ⟨hk,fun alt ↦ miss alt.symm⟩)
      ((flatDividingSubwalls_aux_ranges idx).1.subset (mem_range_self _))
  have jm : M.nodes m ∈ range L.v := ⟨_,hm.symm⟩
  have ja : M.nodes a ∈ range L.v := ⟨_,ha.symm⟩
  let x := s.x e.2
  let y := s.y j e.1
  have hor (u b : Site (r+1)) (near : Tracks.far 1 u b) (hit : sideH x y s.side b) :
      laneH x y s.side u := by
    unfold Tracks.far within close at near
    unfold sideH at hit
    unfold laneH
    omega
  have vert (u b : Site (r+1)) (near : Tracks.far 1 u b) (hit : sideV x y s.side b) :
      laneV x y s.side u := by
    unfold Tracks.far within close at near
    unfold sideV at hit
    unfold laneV
    omega
  have self (u : Site (r+1)) : Tracks.far 1 u u := by unfold Tracks.far within close; omega
  have all (S) := flatDividingSubwalls_aux_respects.cloth tags S
  have pads (S) := flatDividingSubwalls_aux_respects.pad tags S
  rcases flatDividingSubwalls_aux_shortBarriers _ _ _ _ _ _ _ _ fit v z hv mid off with
      ⟨F,S,T,dis,bar,wings⟩|⟨F,S,T,dis,bar,wings⟩
  · obtain ⟨apart,b⟩ := flatDividingSubwalls_aux_carryWings av az (flatDividingSubwalls_aux_tied L) jm ja only dis wings vert
    refine ⟨_,_,_,flatDividingSubwalls_aux_extendedCell fit.toSquare extraX extraY apart
      (flatDividingSubwalls_aux_carryBar M (range L.v) bar (fun u ↦ hor u u (self u))) b,((all _).union (all _)),
      ((readable.union (pads _)).union (pads _)).union (all _),all _⟩
  obtain ⟨apart,b⟩ := flatDividingSubwalls_aux_carryWings av az (flatDividingSubwalls_aux_tied L) jm ja only dis wings hor
  exact ⟨_,_,_,flatDividingSubwalls_aux_extendedCell fit.toSquare extraX extraY apart.symm b
    (flatDividingSubwalls_aux_carryBar M (range L.v) bar (fun u ↦ vert u u (self u))),
    ((readable.union (pads _)).union (pads _)).union (all _),(all _).union (all _),all _⟩

end

section

open Set Shared Shared.WallGraph

variable {J : Type} {p t δ c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_cellData.cell {hh : 2 ≤ h} {s : flatDividingSubwalls_aux_sheet r h p n δ}
    {i : flatDividingSubwalls_aux_inp r} {j : Fin n} {e : Requests p} {S T : Set (Fin i.u)}
    (data : flatDividingSubwalls_aux_cellData hh s X j e i S T) (he : Even h)
    {M : WallGraph.Drawing i.G.tail i.G.head univ (r+1)} (idx : flatDividingSubwalls_aux_index i.H M)
    {f : Fin i.u → J} (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (left : flatDividingSubwalls_aux_respects f S) (right : flatDividingSubwalls_aux_respects f T) :
    ∃ A B F, Cell M (S ∪ T) (s.x e.2) (s.y j e.1) s.side A B F ∧
      flatDividingSubwalls_aux_respects f A ∧ flatDividingSubwalls_aux_respects f B ∧ flatDividingSubwalls_aux_respects f F := by
  rcases data with ⟨div,v,A,B,cross,rfl,rfl⟩|⟨locality,L,path,rfl,rfl⟩
  · exact s.routedCell hh he i j e idx tags div cross left right
  rw [union_empty]
  exact s.shortCell hh he i j e idx tags locality path left

-- Graph Minors XIII (9.1). The rows and columns meet in the diagonal
-- cells. Separate cells can use different kinds of local paths.
private theorem flatDividingSubwalls_aux_sheet.mixedChannels (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (he : Even h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin n) {M : WallGraph.Drawing i.G.tail i.G.head univ (r+1)}
    (idx : flatDividingSubwalls_aux_index i.H M) {f : Fin i.u → J}
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    {U V : Requests p → Set (Fin i.u)}
    (data : ∀ e, flatDividingSubwalls_aux_cellData hh s X j e i (U e) (V e))
    (left : ∀ e, flatDividingSubwalls_aux_respects f (U e)) (right : ∀ e, flatDividingSubwalls_aux_respects f (V e)) :
    ∃ A B, Model i.G (clique p) (flatDividingSubwalls_aux_extendBranch i.G A B) ∧
      (∀ k, flatDividingSubwalls_aux_respects f (A k)) ∧ ∀ k, flatDividingSubwalls_aux_respects f (B k) := by
  let E (e : Requests p) := U e ∪ V e
  have separate : Pairwise (fun a b ↦ Disjoint (E a) (E b)) := fun a b ne ↦
    ((data a).confined he).disjoint ((data b).confined he) ne
  choose A B F cell ra rb rf using fun e ↦ (data e).cell he idx tags (left e) (right e)
  let R := fun a ↦ ⋃ b, A (a,b)
  let C := fun b ↦ ⋃ a, B (a,b)
  let S (a) := (F (a,a) ∪ R a) ∪ C a
  refine ⟨S,F,?_,fun a ↦ ((rf (a,a)).union (flatDividingSubwalls_aux_respects.all (S := fun b ↦ A (a,b))
    (fun b ↦ ra (a,b)))).union (flatDividingSubwalls_aux_respects.all (S := fun b ↦ B (b,a))
      (fun b ↦ rb (b,a))),rf⟩
  apply flatDividingSubwalls_aux_arrayWith neighbors chain i.G.tail i.G.head univ (r+1) M p s.side
    s.x (s.y j) E (s.arrays j).horizontal (s.arrays j).vertical separate A B F cell
  exact flatDividingSubwalls_aux_crissWith i.G.tail i.G.head p R C F (flatDividingSubwalls_aux_extendBranch.model S F)

set_option maxHeartbeats 800000 in
private theorem flatDividingSubwalls_aux_registers.fromCells (R : flatDividingSubwalls_aux_registers c d P X)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (he : Even h) (j : Fin n)
    (S T : Requests p → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (left : ∀ e, flatDividingSubwalls_aux_maskKey P .vertices (S e))
    (right : ∀ e, flatDividingSubwalls_aux_maskKey P .vertices (T e))
    (paths : ∀ e i w, P i w → flatDividingSubwalls_aux_cellData hh s X j e i (S e i) (T e i)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let f (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) :=
    (flatDividingSubwalls_aux_tags (R.M i) v, {e | v ∈ S e i}, {e | v ∈ T e i})
  apply R.bank.byConnectors f
  · rintro ⟨k,L,D⟩
    have a := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt P .vertices) (fun e z ↦ z.2 ∈ S e z.1) left L
    have b := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt P .vertices) (fun e z ↦ z.2 ∈ T e z.1) right D
    exact ((R.tags k).and (a.and b)).congr fun _ ↦ by simp only [f,Prod.mk.injEq]; rfl
  intro i w q
  apply s.mixedChannels hh he i j (R.idx i) (f := f i) (X := X)
    (U := fun e ↦ S e i) (V := fun e ↦ T e i)
    (fun _ _ e ↦ congrArg Prod.fst e) (fun e ↦ paths e i w q)
  · intro e x y eq
    exact (Set.ext_iff.mp (congrArg (fun u ↦ u.2.1) eq) e).mp
  intro e x y eq
  exact (Set.ext_iff.mp (congrArg (fun u ↦ u.2.2) eq) e).mp

end

section

open Set Shared Shared.WallGraph

variable {p t δ c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_goodCell (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p) (i : flatDividingSubwalls_aux_inp r) :=
  let W := flatDividingSubwalls_aux_wallAt hh (s.maps j e) i
  (dividing i.H W (flatDividingSubwalls_aux_allowed X i) ∧ ¬ W.flat (flatDividingSubwalls_aux_allowed X i)) ∨
    (¬ dividing i.H W (flatDividingSubwalls_aux_allowed X i) ∧ ¬ flatDividingSubwalls_aux_remote hh s X j e i)

private theorem flatDividingSubwalls_aux_registers.cellTest (R : flatDividingSubwalls_aux_registers c d P X)
    (hh : 2 ≤ h) (he : Even h) (s : flatDividingSubwalls_aux_sheet r h p n δ) (j : Fin n) (e : Requests p) :
    flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_goodCell hh s X j e) := by
  have free := R.bank.stable.scratch
  obtain ⟨div,cross⟩ := R.bank.verdicts hh he R.M R.idx R.tags R.steps R.mask (s.maps j e)
  have short := flatDividingSubwalls_aux_trial.and free (div.neg free) ((R.remote hh s j e).neg free)
  apply ((flatDividingSubwalls_aux_trial.and free (cross.neg free) (short.neg free)).neg free).congr
  intro i
  unfold flatDividingSubwalls_aux_goodCell
  rw [← not_or,not_not]

private def flatDividingSubwalls_aux_recordCell (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (hh : 2 ≤ h) (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (j : Fin n) (e : Requests p) :=
  ∃ S T : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u), flatDividingSubwalls_aux_maskKey P .vertices S ∧
    flatDividingSubwalls_aux_maskKey P .vertices T ∧ ∀ i w, P i w → flatDividingSubwalls_aux_cellData hh s X j e i (S i) (T i)

private theorem flatDividingSubwalls_aux_recordCell.restrict {hh : 2 ≤ h} {s : flatDividingSubwalls_aux_sheet r h p n δ}
    {j : Fin n} {e : Requests p} {Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    (saved : flatDividingSubwalls_aux_recordCell P hh s X j e) (keep : ∀ i w, Q i w → P i w) :
    flatDividingSubwalls_aux_recordCell Q hh s X j e := by
  obtain ⟨S,T,left,right,hit⟩ := saved
  exact ⟨S,T,left.restrict keep,right.restrict keep,fun i w q ↦ hit i w (keep _ _ q)⟩

-- Graph Minors XIII (9.7). Use (8.1) only for the dividing
-- compasses. For a short path the second mask is empty.
private theorem flatDividingSubwalls_aux_registers.findCell (R : flatDividingSubwalls_aux_registers c d P X)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (he : Even h) (j : Fin n) (e : Requests p)
    (ok : ∀ i w, P i w → flatDividingSubwalls_aux_goodCell hh s X j e i)
    (D : Set (Requests p))
    (which : ∀ i w, P i w → (e ∈ D ↔ dividing i.H (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i) (flatDividingSubwalls_aux_allowed X i))) :
    ∃ a b Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive a b Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_recordCell Q hh s X j e := by
  by_cases cross : e ∈ D
  · have div := fun i w q ↦ (which i w q).mp cross
    obtain ⟨a,b,Q,run,g,keep,S,T,left,right,hit⟩ := R.findCross hh he (s.maps j e)
      (fun i w q ↦ ((ok i w q).resolve_right (fun h ↦ h.1 (div i w q))).2)
    exact ⟨a,b,Q,run,g,keep,S,T,left,right,
      fun i w q ↦ .inl ⟨div i w (keep _ _ q),hit i w q⟩⟩
  have nondiv := fun i w q ↦ mt (which i w q).mpr cross
  obtain ⟨_,_,Q,run,a,keep,edges⟩ := R.offWall
  obtain ⟨Z⟩ := R.limit a keep
  let g := s.maps j e
  have yes (i w) (q : Q i w) : flatDividingSubwalls_aux_joinable i.G i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
      (flatDividingSubwalls_aux_outsiders hh g i) (flatDividingSubwalls_aux_insiders hh g i) := by
    obtain ⟨L,x,y,off,es⟩ := not_not.mp (nondiv _ _ (keep _ _ q))
    have path : flatDividingSubwalls_aux_passage i.H.verticesᶜ (flatDividingSubwalls_aux_allowed X i \ i.H.steps)
        (flatDividingSubwalls_aux_insiders hh g i) (flatDividingSubwalls_aux_outsiders hh g i) L :=
      ⟨x,y,fun _ hv ↦ Set.disjoint_left.mp off hv,es⟩
    exact path.joinable.symm
  obtain ⟨u,v,T,L,step,b,prior,key,path⟩ := a.passage (S := fun i ↦ i.H.verticesᶜ)
    edges (flatDividingSubwalls_aux_pred.neg Z.host) (Z.endMasks hh g).2 (Z.endMasks hh g).1 yes
  have prev : ∀ i w, T i w → P i w := fun _ _ q ↦ keep _ _ (prior _ _ q)
  refine ⟨u,v,T,run.schedule.seq step,b,prev,fun i ↦ range (L i).v,fun _ ↦ ∅,
    flatDividingSubwalls_aux_indexed.mask (L := L) key,flatDividingSubwalls_aux_pred.const False,?_⟩
  intro i w q
  have short := (ok i w (prev _ _ q)).resolve_left (fun h ↦ nondiv _ _ (prev _ _ q) h.1)
  exact .inr ⟨short.2,L i,path _ _ q,rfl,rfl⟩

private theorem flatDividingSubwalls_aux_registers.findCells (R : flatDividingSubwalls_aux_registers c d P X)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (he : Even h) (j : Fin n)
    (ok : ∀ i w, P i w → ∀ e, flatDividingSubwalls_aux_goodCell hh s X j e i)
    (D : Set (Requests p))
    (which : ∀ i w, P i w → ∀ e, e ∈ D ↔ dividing i.H (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i) (flatDividingSubwalls_aux_allowed X i))
    (L : Finset (Requests p)) :
    ∃ a b Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive a b Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ e ∈ L, flatDividingSubwalls_aux_recordCell Q hh s X j e := by
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨c,d,P,(flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ q ↦ q)).schedule,R.bank,
      fun _ _ q ↦ q,by simp⟩
  | @insert e L fresh ih =>
    obtain ⟨a,b,T,start,bank,prev,old⟩ := ih
    obtain ⟨Z⟩ := R.limit bank prev
    obtain ⟨u,v,Q,run,g,keep,hit⟩ := Z.findCell s hh he j e (fun i w q ↦ ok i w (prev i w q) e)
      D (fun i w q ↦ which i w (prev i w q) e)
    refine ⟨u,v,Q,start.seq run,g,fun i w q ↦ prev _ _ (keep i w q),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|done
    · exact hit
    exact (old _ done).restrict keep

private theorem flatDividingSubwalls_aux_registers.goodArray (R : flatDividingSubwalls_aux_registers c d P X)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (he : Even h) (j : Fin n)
    (ok : ∀ i w, P i w → ∀ e, flatDividingSubwalls_aux_goodCell hh s X j e i) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let div (e : Requests p) (i : flatDividingSubwalls_aux_inp r) :=
    dividing i.H (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i) (flatDividingSubwalls_aux_allowed X i)
  let F (D : Set (Requests p)) (i : flatDividingSubwalls_aux_inp r) := ∀ e, e ∈ D ↔ div e i
  have test (D : Set (Requests p)) : flatDividingSubwalls_aux_trial r P (F D) := by
    apply flatDividingSubwalls_aux_trial.all R.bank.stable.scratch (R := fun e i ↦ e ∈ D ↔ div e i)
    intro e
    have a : flatDividingSubwalls_aux_trial r P (div e) :=
      (R.bank.verdicts hh he R.M R.idx R.tags R.steps R.mask (s.maps j e)).1
    by_cases h : e ∈ D
    · exact a.congr fun _ ↦ by simp [h]
    exact (a.neg R.bank.stable.scratch).congr fun _ ↦ by simp [h]
  have go (D) : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ F D i) (flatDividingSubwalls_aux_accepted p t h) := by
    let B := R.whereIs (F D)
    obtain ⟨a,b,Q,start,bank,keep,paths⟩ := B.findCells s hh he j
      (fun i w q ↦ ok i w q.1) D (fun _ _ q ↦ q.2) Finset.univ
    obtain ⟨Z⟩ := B.limit bank keep
    choose S T left right hits using fun e ↦ paths e (Finset.mem_univ _)
    exact start.seq (Z.fromCells s hh he j S T left right hits)
  apply (flatDividingSubwalls_aux_schedule.first Finset.univ F (fun D _ ↦ test D) (fun D _ ↦ go D)).strengthen
  exact fun i _ q ↦ ⟨q,{e | div e i},Finset.mem_univ _,fun _ ↦ Iff.rfl⟩

end

section

open Set Shared Shared.WallGraph

variable {p t δ c d k N : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Graph Minors XIII (9.4), step 3. If every array has a square
-- which supplies neither kind of strand pair, sample one such
-- square per array. Each nondividing sample has a remote path.
private theorem flatDividingSubwalls_aux_registers.splitMixed (R : flatDividingSubwalls_aux_registers c d P X) (hh : 2 ≤ h) (he : Even h)
    (s : flatDividingSubwalls_aux_sheet r h p n δ) (many : t + p.choose 2 + 1 + k ≤ n)
    (small : ∀ i w, P i w → (X i).ncard < p.choose 2)
    (escape : ∀ (f : Fin n → Requests p) (e : Fin k ↪ Fin n), flatDividingSubwalls_aux_schedule r
      (fun i w ↦ P i w ∧ ∀ j, flatDividingSubwalls_aux_remote hh s X (e j) (f (e j)) i) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let D := flatDividingSubwalls_aux_goodCell hh s X
  let full (j : Fin n) (i : flatDividingSubwalls_aux_inp r) := ∀ e, D j e i
  have test (j e) : flatDividingSubwalls_aux_trial r P (D j e) := R.cellTest hh he s j e
  let F (f : Fin n → Fin p × Fin p) (i : flatDividingSubwalls_aux_inp r) := ∀ j, ¬ D j (f j) i
  have all (j : Fin n) : flatDividingSubwalls_aux_trial r P (full j) :=
    flatDividingSubwalls_aux_trial.all R.bank.stable.scratch (R := D j) (test j)
  have samples (f) : flatDividingSubwalls_aux_trial r P (F f) :=
    flatDividingSubwalls_aux_trial.all R.bank.stable.scratch (R := fun j i ↦ ¬ D j (f j) i)
      (fun j ↦ (test j (f j)).neg R.bank.stable.scratch)
  have go (f) : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ F f i) (flatDividingSubwalls_aux_accepted p t h) := by
    let B := R.whereIs (F f)
    let miss (i : flatDividingSubwalls_aux_inp r) := ¬ ∃ Y ⊆ X i, ∃ W, flatFamily i.H p t h Y W
    apply B.bank.tryDeletion hh he B.M B.idx B.tags B.steps X B.mask
      (fun i w q ↦ small i w q.1)
    let C := B.whereIs miss
    apply C.bank.failed hh he C.M C.idx C.tags C.steps C.mask (fun i w q ↦ small i w q.1.1)
      (flatDividingSubwalls_aux_samples s f) many (fun i _ _ ↦ s.disjoint hh i f)
      (fun _ _ q ex ↦ q.2 ⟨_,Subset.rfl,ex⟩)
    · intro e
      apply (escape f e).strengthen
      intro i w q
      refine ⟨q.1.1.1,fun j ↦ ?_⟩
      by_contra absent
      exact q.1.1.2 (e j) (.inr ⟨q.2 j,absent⟩)
    intro e
    apply flatDividingSubwalls_aux_pass.schedule
    apply flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle
    exact fun _ _ q ↦ (q.1.1.2 (e 0) (.inl (q.2 0))).elim
  have mixed (j) : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ full j i) (flatDividingSubwalls_aux_accepted p t h) :=
    (R.whereIs (full j)).goodArray s hh he j (fun _ _ q ↦ q.2)
  apply flatDividingSubwalls_aux_schedule.select R.bank.stable.scratch full all mixed
  apply (flatDividingSubwalls_aux_schedule.first Finset.univ F (fun f _ ↦ samples f) (fun f _ ↦ go f)).strengthen
  rintro i w ⟨q,each⟩
  choose f hf using fun j ↦ not_forall.mp (each j)
  exact ⟨q,f,Finset.mem_univ _,hf⟩

-- Graph Minors XIII (9.2)–(9.4). Keep the arms when a new centre
-- is deleted. After binom(p,2) deletions (7.5)–(7.6) finish the model.
private theorem flatDividingSubwalls_aux_registers.iterateMixed (hh : 2 ≤ h) (he : Even h)
    (s : flatDividingSubwalls_aux_sheet r h p N δ) (many : t + p.choose 2 + 1 + k ≤ N)
    (hp : 0 < p.choose 2) (enough : flatDividingSubwalls_aux_enoughLong p n)
    (space : flatDividingSubwalls_aux_clearance p ≤ δ) (depth : flatDividingSubwalls_aux_insetSize p ≤ δ)
    (large : flatDividingSubwalls_aux_demand p (flatDividingSubwalls_aux_fanSize (p.choose 2)) n ≤ k)
    (fuel j : ℕ) (count : j + fuel = p.choose 2) (R : flatDividingSubwalls_aux_registers c d P X)
    (L : flatDividingSubwalls_aux_stock (flatDividingSubwalls_aux_fanSize (p.choose 2)) (flatDividingSubwalls_aux_clearance p) j P X) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have wide : flatDividingSubwalls_aux_radius p ≤ flatDividingSubwalls_aux_clearance p := by
    unfold flatDividingSubwalls_aux_radius flatDividingSubwalls_aux_clearance flatDividingSubwalls_aux_pitch
    exact Nat.mul_le_mul (by omega) (by omega)
  have pos : 0 < flatDividingSubwalls_aux_fanSize (p.choose 2) := by unfold flatDividingSubwalls_aux_fanSize; omega
  induction fuel generalizing j c d P X with
  | zero =>
    rw [Nat.add_zero] at count
    subst j
    exact R.stop hp L
  | succ fuel ih =>
    apply R.splitMixed hh he s many (fun i w q ↦ by rw [L.size i w q]; omega)
    intro f e
    apply (R.whereIs (fun i ↦ ∀ j, flatDividingSubwalls_aux_remote hh s X (e j) (f (e j)) i)).remoteStar
      hh s hp enough wide pos space depth large f e (fun _ _ q ↦ q.2)
    intro a b Q bank keep S
    have prior : ∀ i w, Q i w → P i w := fun _ _ q ↦ (keep _ _ q).1
    obtain ⟨T⟩ := R.limit bank prior
    have cut : flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ S.center i ∪ X i) :=
      flatDividingSubwalls_aux_pred.or S.read T.mask
    exact ih (j+1) (by omega) ⟨bank,T.M,T.idx,T.tags,T.steps,cut⟩ (L.add pos prior S)

end

/-- Theorem 8.9 (Flat dividing subwalls, Robertson and Seymour). For fixed p, t and h,
find a clique minor or t disjoint flat dividing subwalls after a small deletion. The cost is
polynomial in m+u+1 in Appendix A and O((u+1)(m+u+1)) steps on a random-access machine,
using only bits and polynomially bounded indices. The input identifies the wall of height h'. -/
theorem flatDividingSubwalls (p t h : ℕ) (hh : 2 ≤ h) (he : Even h) :
    ∃ (h' : ℕ) (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      Even h' ∧ p^2+2 ≤ h' ∧
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ (h'+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) := by
  by_cases small : p ≤ 2 ∨ t = 0
  · obtain ⟨q,code,c,d,e,run⟩ := flatDividingSubwalls_aux_base p t h (2*(p^2+1)) small
    exact ⟨_,q,code,c,d,e,even_two_mul _,by omega,run⟩
  -- Graph Minors XIII (9.3)–(9.7). Run the bounded sequence of
  -- dividing tests, searches for crosses and deletions of star centres.
  have many : 0 < p.choose 2 := Nat.choose_pos (by omega)
  obtain ⟨n,enough⟩ := flatDividingSubwalls_aux_outlets.long p many
  let l := flatDividingSubwalls_aux_fanSize (p.choose 2)
  let m := flatDividingSubwalls_aux_clearance p
  let δ := max m (flatDividingSubwalls_aux_insetSize p)
  let k := flatDividingSubwalls_aux_demand p l n
  obtain ⟨r,even,high,⟨s⟩⟩ := flatDividingSubwalls_aux_sheets (t+p.choose 2+k) p h δ hh he
  suffices solve : ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) by
    obtain ⟨q,code,c,d,e,run⟩ := solve
    exact ⟨r,q,code,c,d,e,even,high,run⟩
  apply flatDividingSubwalls_aux_execute (p := p) (t := t) (h := h)
  apply flatDividingSubwalls_aux_acceptRun
  choose M index using fun i : flatDividingSubwalls_aux_inp r ↦ flatDividingSubwalls_aux_draw i.H i.full.2.2
  have idx := fun i ↦ (index i).some
  obtain ⟨P,start,archive,steps,tags⟩ :=
    flatDividingSubwalls_aux_prepare (flatDividingSubwalls_aux_capacity p t) (flatDividingSubwalls_aux_tableCount r + 5) (by omega) M idx
  apply start.seq
  let R : flatDividingSubwalls_aux_registers _ _ P (fun _ ↦ ∅) :=
    ⟨archive,M,idx,tags,steps,flatDividingSubwalls_aux_pred.const False⟩
  exact flatDividingSubwalls_aux_registers.iterateMixed (n := n) (k := k) hh he s (by omega) many enough
    (le_max_left _ _) (le_max_right _ _) le_rfl (p.choose 2) 0 (by omega) R
    (flatDividingSubwalls_aux_stock.empty l m P)

end GroupOptimization.DeltaModularIP.Disk
end

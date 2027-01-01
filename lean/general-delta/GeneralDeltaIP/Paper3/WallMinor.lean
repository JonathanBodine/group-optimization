import GeneralDeltaChallenges.Paper3WallPacking
import GeneralDeltaIP.WallGraphPair.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-!
Keep explicit graph branch sets in the WallGraph saturation and tile
proofs. Neither dual exclusion nor a matroid representation hypothesis
is imposed on the graph.
-/

def DirectJoinClique : Prop :=
  ∀ {M V : Type} (a b : M → V) (p : ℕ)
    (A : Fin p → Set V) (B : Requests p → Set V),
    (∀ i, Tied a b Set.univ (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
    (∀ i, Contacts a b (B i) (A i.1) (A i.2)) →
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) →
      CliqueModel a b p

def DirectManySpans : Prop :=
  ∀ {M V I : Type} [Fintype I] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (p : ℕ) (x : I × Bool → Tracks.Mark W.d) (S : I → Set V),
    p*p ≤ Fintype.card I → 2*spacing p ≤ h → Spans W x S (spacing p) →
    CliqueModel a b p

def DirectSaturate : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (p : ℕ),
    ¬ CliqueModel a b p → 2*spacing p ≤ h → Nonempty (Reserve W p)

def DirectArrest : Prop :=
  ∀ {M V I : Type} [Fintype M] [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
    (d p : ℕ), ¬ CliqueModel a b p → 2*spacing p ≤ h →
    Blocks W B (spacing p) → Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
    degree a b Y d → Tied a b Y T → quota d (p*p) ≤ Fintype.card I →
    ∃ (i : I) (D K : Set V), D ⊆ A ∪ T ∧ D.ncard < Fintype.card I ∧ Blocked a b (B i) A T D K

def DirectQuiet : Prop :=
  ∀ p l, ∃ h₀, ∀ h : ℕ, h₀ ≤ h → ∀ {M V : Type} [Fintype M] [Fintype V]
    (a b : M → V) (X : Set M), ¬ CliqueModel a b p → ∀ W : Drawing a b X h,
    ∃ (D : Set V) (t : ℕ), D.ncard < exteriorSize p ∧ 1 ≤ t ∧ t+l < h ∧
      Secure W (patch W t t l) D (spacing p)

def DirectCrissCross : Prop :=
  ∀ {M V : Type} (a b : M → V) (p : ℕ) (R C : Fin p → Set V) (F : Requests p → Set V),
    (∀ i, Tied a b Set.univ (R i)) → (∀ i, Tied a b Set.univ (C i)) →
    Pairwise (fun i j ↦ Disjoint (R i) (R j)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
    (∀ i j, Disjoint (R i) (C j)) → Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
    (∀ i, Contacts a b (F i) (R i.1) (C i.2)) →
    (∀ i j, i.1 ≠ j → Disjoint (F i) (R j)) →
    (∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) →
      CliqueModel a b p

def DirectTiledClique : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V),
    Lineup x w → Lineup y w → Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
    (∀ i : Requests p, Square h (x i.2) (y i.1) w ∧ x i.2+w+4 < 2*h ∧
      y i.1+w+4 < h ∧ Tile W (E i) (x i.2) (y i.1) w) →
        CliqueModel a b p

section

theorem directJoinClique : DirectJoinClique := by
  intro M V a b p A B tied apart contact disjoint outside
  choose S sub conn meets avoids bridge using fun (i j : Fin p) (ne : i ≠ j) ↦
    splitContact a b (B (i,j)) (A i) (A j) (apart ne) (contact (i,j))
  let U (i : Fin p) := A i ∪ {v | ∃ j, ∃ ne : i ≠ j, v ∈ S i j ne}
  have base (i : Fin p) : A i ⊆ U i := Set.subset_union_left
  have added (i j : Fin p) (ne : i ≠ j) : S i j ne ⊆ U i :=
    fun _ h ↦ .inr ⟨j, ne, h⟩
  have avoidsOther (i j k : Fin p) (ne : i ≠ j) (diff : i ≠ k) :
      Disjoint (S i j ne) (A k) := by
    by_cases same : j = k
    · subst k
      exact avoids i j ne
    exact (outside (i,j) k diff same).mono_left (sub i j ne)
  have nonempty (i : Fin p) : (A i).Nonempty := by
    obtain ⟨v, _, h⟩ := (contact (i,i)).2.1
    exact ⟨v, h⟩
  refine ⟨U,fun i ↦ (nonempty i).mono (base i),?_,?_,?_⟩
  · intro i j diff
    apply Set.disjoint_left.mpr
    intro v vi vj
    rcases vi with vi | ⟨k, ik, vi⟩ <;> rcases vj with vj | ⟨l, jl, vj⟩
    · exact Set.disjoint_left.mp (apart diff) vi vj
    · exact Set.disjoint_left.mp (avoidsOther j l i jl (Ne.symm diff)) vj vi
    · exact Set.disjoint_left.mp (avoidsOther i k j ik diff) vi vj
    have separate : (i,k) ≠ (j,l) := fun eq ↦ diff (congrArg Prod.fst eq)
    exact Set.disjoint_left.mp (disjoint separate) (sub i k ik vi) (sub j l jl vj)
  · intro i w eq
    obtain ⟨x, hx⟩ := nonempty i
    have constant (v : V) (hv : v ∈ U i) : w v = w x := by
      rcases hv with hv | ⟨j, ne, hv⟩
      · exact tied i w (fun s hs t ht ↦ eq s (base i hs) t (base i ht)) v hv x hx
      have inc := Set.union_subset (added i j ne) (base i)
      exact ((conn i j ne).merge (tied i) (meets i j ne)) w
        (fun s hs t ht ↦ eq s (inc hs) t (inc ht)) v (.inl hv) x (.inr hx)
    exact fun u hu v hv ↦ (constant u hu).trans (constant v hv).symm
  intro i j ne
  obtain ⟨e, ⟨l, r⟩ | ⟨l, r⟩⟩ := bridge i j ne
  · exact ⟨_,added i j ne l, _,base j r,e,trivial,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,added i j ne r, _,base j l,e,trivial,.inr ⟨rfl,rfl⟩⟩

end

section

open Tracks

/-- Route two ends per request to their assigned branch sets. Every other
branch set misses the chord since it contains neither end and lies on the wall. -/
theorem directManySpans_of_channel (channels : Channel) (joinAll : DirectJoinClique) : DirectManySpans := by
  intro M V I _ a b X h W p x S many size spans
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Requests p) ≤ Fintype.card I by simpa [Requests] using many)
  let f : Requests p × Bool → I × Bool := Prod.map e id
  have inj : Function.Injective f := fun _ _ eq ↦
    Prod.ext (e.injective (congrArg Prod.fst eq)) (congrArg (@Prod.snd I Bool) eq)
  have clear : Clear W.d (x ∘ f) (spacing p) :=
    ⟨fun i ↦ spans.1.1 (f i), fun i j near ↦ inj (spans.1.2 (f i) (f j) near)⟩
  have enough : Fintype.card (Requests p × Bool) + Fintype.card (Fin p) ≤ widthNeed p := by
    simp [Requests, widthNeed, mul_comm, mul_assoc]
  obtain ⟨A, dis, wall, ends⟩ :=
    channels a b X h W (widthNeed p) (x ∘ f) (fun i ↦ part i.1 i.2) enough size clear
  have left (i : Requests p) : W.nodes (x (e i, false)) ∈ A i.1 := ends (i, false)
  have right (i : Requests p) : W.nodes (x (e i, true)) ∈ A i.2 := ends (i, true)
  refine joinAll a b p A (S ∘ e) (fun i ↦ (wall i).2.more (Set.subset_univ X)) dis ?_
    (fun i j ne ↦ spans.2.2 (e.injective.ne ne)) ?_
  · intro i
    obtain ⟨l, r, tied, _⟩ := spans.2.1 (e i)
    exact ⟨tied, ⟨_, l, left i⟩, ⟨_, r, right i⟩⟩
  intro i j hl hr
  apply Set.disjoint_left.mpr
  intro v chord branch
  obtain ⟨z, rfl⟩ := (wall j).1 branch
  rcases (spans.2.1 (e i)).2.2.2 z chord with rfl | rfl
  · exact Set.disjoint_left.mp (dis hl) (left i) branch
  exact Set.disjoint_left.mp (dis hr) (right i) branch

end

section

open Tracks
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {h n d : ℕ} {W : Drawing a b X h}
  {x : Fin n × Bool → Tracks.Mark W.d} {S : Fin n → Set V}

theorem directAddChord (spans : Spans W x S d) {u v : Tracks.Mark W.d}
    (hu : admissible W x d u) (hv : admissible W x d v) {T : Set V} (chord : Chord W u v T)
    (dis : ∀ i, Disjoint T (S i)) (sep : ¬ far d (owner W.d u) (owner W.d v)) :
    ∃ (y : Fin (n+1) × Bool → Tracks.Mark W.d) (R : Fin (n+1) → Set V), Spans W y R d := by
  let z : Bool → Tracks.Mark W.d := fun b ↦ if b then v else u
  have ok (b) : admissible W x d (z b) := by cases b <;> [exact hu; exact hv]
  let y : Fin (n+1) × Bool → Tracks.Mark W.d :=
    fun i ↦ Fin.cons (α := fun _ ↦ Tracks.Mark W.d) (z i.2) (fun j ↦ x (j, i.2)) i.1
  let R : Fin (n+1) → Set V := Fin.cons T S
  have old (i : Fin n) (b) : y (i.succ, b) = x (i, b) := Fin.cons_succ ..
  have keep (i : Fin n) : R i.succ = S i := Fin.cons_succ ..
  refine ⟨y, R, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases i using Fin.cases with
    | zero => exact (ok b).1
    | succ i => rw [old]; exact spans.1.1 (i, b)
  · rintro ⟨i, b⟩ ⟨j, c⟩ near
    change far d (owner W.d (y (i, b))) (owner W.d (y (j, c))) at near
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        cases b <;> cases c
        · rfl
        · exact (sep near).elim
        · exact (sep ⟨near.1.symm, near.2.symm⟩).elim
        rfl
      | succ j =>
        rw [old] at near
        exact ((ok b).2 (j, c) near).elim
    | succ i =>
      rw [old] at near
      cases j using Fin.cases with
      | zero => exact ((ok c).2 (i, b) ⟨near.1.symm, near.2.symm⟩).elim
      | succ j =>
        rw [old] at near
        exact congrArg (Prod.map Fin.succ id) (spans.1.2 (i, b) (j, c) near)
  · intro i
    cases i using Fin.cases with
    | zero => exact chord
    | succ i => rw [old, old, keep]; exact spans.2.1 i
  intro i j ne
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => rw [keep]; exact dis j
  | succ i =>
    rw [keep]
    cases j using Fin.cases with
    | zero => exact (dis i).symm
    | succ j =>
      rw [keep]
      exact spans.2.2 (fun eq ↦ ne (congrArg Fin.succ eq))

/-- If shrinking the current family never gives a reserve, another separated
chord can be added to the shrunken family. -/
theorem directSaturate_of_paths (limit : DirectManySpans) (shrink : ThinPath) : DirectSaturate := by
  intro M V _ _ a b X h W p lacks size
  by_contra fail
  have build (n : ℕ) (bound : n ≤ p*p) :
      ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S (spacing p) := by
    induction n with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i.1, Fin.elim0, ⟨fun i ↦ Fin.elim0 i.1,
        fun i ↦ Fin.elim0 i.1⟩, fun i ↦ Fin.elim0 i, ?_⟩
      exact fun {i} ↦ Fin.elim0 i
    | succ n ih =>
      obtain ⟨x, S, spans⟩ := ih (by omega)
      choose Y T spec using fun i ↦ shrink a b Set.univ (S i) (spans.2.1 i).2.2.1
        _ (spans.2.1 i).1 _ (spans.2.1 i).2.1
      have small : Spans W x T (spacing p) := by
        refine ⟨spans.1, ?_, fun i j ne ↦ (spans.2.2 ne).mono (spec i).2.1 (spec j).2.1⟩
        intro i
        obtain ⟨sub, inc, left, right, tied, _⟩ := spec i
        exact ⟨left, right, tied.more sub, fun z hz ↦ (spans.2.1 i).2.2.2 z (inc hz)⟩
      by_contra stuck
      apply fail
      refine ⟨⟨n, by omega, x, T, Y, small, fun i ↦ (spec i).2.2.2.2.2,
        fun i ↦ (spec i).2.2.2.2.1, ?_⟩⟩
      intro u v hu hv R chord dis
      by_contra sep
      exact stuck (directAddChord small hu hv chord dis sep)
  obtain ⟨x, S, spans⟩ := build (p*p) le_rfl
  exact lacks (limit a b X h W p x S (by simp) size spans)

end

section

theorem directManySpans : DirectManySpans := directManySpans_of_channel channel directJoinClique

end

section

theorem directArrest : DirectArrest := by
  intro M V I _ _ _ a b X h W B A T Y d p lack high blocks away apart low tied size
  have miss (i) := away.mono_left (blocks.1 i)
  have disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,rfl⟩ := blocks.1 i hi
    exact ne (blocks.2.2 i j x x hi hj (by unfold Tracks.far Tracks.within Tracks.close; omega))
  rcases blockMenger a b B A T disj miss apart with arms | cut
  · obtain ⟨x,S,spans⟩ := escapeSpans a b X h W B A T Y d (p*p) _ blocks miss away
      apart low tied size arms
    exact (lack (directManySpans a b X h W p x S (by simp) high spans)).elim
  exact cut

theorem directSaturate : DirectSaturate := directSaturate_of_paths directManySpans thinPath

end

section

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem directQuiet_of_plot (slots : Plot) : DirectQuiet := by
  intro p l
  obtain ⟨g₀,pack⟩ := slots (exteriorSize p) (spacing p) l
  let g := 2*(g₀ + spacing p + 2) + 1
  obtain ⟨h₀,find⟩ := clearFrame p g
  refine ⟨h₀ + 2*spacing p,?_⟩
  intro h high M V _ _ a b X miss W
  obtain ⟨C⟩ := directSaturate a b X h W p miss (by omega)
  obtain ⟨t,first,last,ok⟩ := find a b X h W C (by omega)
  obtain ⟨R,copy⟩ := translate a b X h W g t t (by unfold g; omega) (by unfold g; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨avoid,Y,thin,joined⟩ := exteriorSupport a b X h W p C t g R copy first last ok
  obtain ⟨i,blocks,bounds⟩ :=
    pack a b X h g t W R (by unfold g; omega) (by omega) copy
  let T := exterior W C t g
  let A := (Set.range W.nodes ∪ T)ᶜ
  have apart : Disjoint A T := Set.disjoint_left.mpr fun _ ha ht ↦ ha (.inr ht)
  have safe : Disjoint (Set.range R.nodes) (A ∪ T) := by
    apply Set.disjoint_left.mpr
    rintro v hv (ha | ht)
    · exact ha (.inl (copy.sub hv))
    exact Set.disjoint_left.mp avoid hv ht
  obtain ⟨k,D,K,sub,size,blocked⟩ := directArrest a b X g R _ A T Y _ p miss
    (by unfold g; omega) blocks safe apart thin joined (by rw [Fintype.card_fin]; exact le_rfl)
  rw [Fintype.card_fin] at size
  exact ⟨D,i k,size,(bounds k).1,(bounds k).2,
    sealPatch a b X h W p C t g _ D K ok ((blocks.1 k).trans copy.sub)
      (safe.mono (blocks.1 k) sub) blocked⟩

end

section

theorem directCrissCross : DirectCrissCross := by
  intro M V a b p R C F rowT colT rows cols sep boxes connects rowMiss colMiss
  let U (i) := (F (i,i) ∪ R i) ∪ C i
  have held (i) : Tied a b Set.univ (U i) := by
    obtain ⟨t,hr,z,hz,hc⟩ := connects (i,i)
    exact (t.merge (rowT i) hr).merge (colT i) ⟨z,.inl hz,hc⟩
  apply directJoinClique a b p U F held
  · intro i j diff
    have ne : (i,i) ≠ (j,j) := fun e ↦ diff (congrArg Prod.fst e)
    simp only [U,Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨⟨⟨boxes ne,(rowMiss (j,j) _ diff.symm).symm⟩,(colMiss (j,j) _ diff.symm).symm⟩,
      ⟨⟨rowMiss (i,i) _ diff,rows diff⟩,(sep j i).symm⟩⟩,
      ⟨⟨colMiss (i,i) _ diff,sep i j⟩,cols diff⟩⟩
  · intro i
    obtain ⟨t,⟨x,hx,hr⟩,y,hy,hc⟩ := connects i
    exact ⟨t,⟨x,hx,.inl (.inr hr)⟩,y,hy,.inr hc⟩
  · exact boxes
  intro i j dr dc
  have ne : i ≠ (j,j) := fun e ↦ dr (congrArg Prod.fst e)
  exact Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨boxes ne,rowMiss i j dr⟩,colMiss i j dc⟩

end

section

theorem directSameIndex {p w : ℕ} {x : Fin p → ℕ} (arr : Lineup x w) {i j : Fin p}
    (left : x i ≤ x j + w + 3) (right : x j ≤ x i + w + 3) : i = j := by
  rcases lt_trichotomy i j with lt | eq | lt
  · have := arr.1 i j lt
    omega
  · exact eq
  have := arr.1 j i lt
  omega

theorem directTiledClique_of_cells (extend : ExtendTile) (touch : Neighbors)
    (link : Chain) (make : DirectCrissCross) : DirectTiledClique := by
  intro M V a b X h W p w x y E cols rows off tiles
  choose A B F cell using fun i : Requests p ↦
    extend a b X h W (E i) (x i.2) (y i.1) w (tiles i).1 (tiles i).2.1
      (tiles i).2.2.1 (tiles i).2.2.2
  let R (i : Fin p) := ⋃ j, A (i,j)
  let C (j : Fin p) := ⋃ i, B (i,j)
  have common (i j : Requests p) (v : V) (hi : v ∈ A i ∪ B i) (hj : v ∈ A j ∪ B j) :
      i = j ∨ v ∈ Set.range W.nodes := by
    by_cases eq : i = j
    · exact .inl eq
    right
    by_contra outside
    exact Set.disjoint_left.mp (off eq) (((cell i).support hi).resolve_left outside)
      (((cell j).support hj).resolve_left outside)
  have rowRow (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ A j) : i.1 = j.1 := by
    rcases common i j v (.inl hi) (.inl hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).rowSpan z hi
    have r := (cell j).rowSpan z hj
    apply directSameIndex rows <;> omega
  have colCol (i j : Requests p) (v : V) (hi : v ∈ B i) (hj : v ∈ B j) : i.2 = j.2 := by
    rcases common i j v (.inr hi) (.inr hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).colSpan z hi
    have r := (cell j).colSpan z hj
    apply directSameIndex cols <;> omega
  have rowCol (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ B j) : False := by
    have eq : i = j := by
      rcases common i j v (.inl hi) (.inr hj) with eq | ⟨z, rfl⟩
      · exact eq
      have l := (cell i).rowSpan z hi
      have r := (cell j).colSpan z hj
      exact Prod.ext (directSameIndex rows (by omega) (by omega)) (directSameIndex cols (by omega) (by omega))
    subst j
    exact Set.disjoint_left.mp (cell i).separate hi hj
  refine make a b p R C F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    apply link a b p (fun j ↦ A (i,j)) (fun j ↦ (cell (i,j)).across)
    intro j k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (i,k))).1 (cols.2 j k next) rfl
  · intro j
    apply link a b p (fun i ↦ B (i,j)) (fun i ↦ (cell (i,j)).along)
    intro i k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (k,j))).2 (rows.2 i k next) rfl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (rowRow (i,k) (j,l) v hk hl)
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (colCol (k,i) (l,j) v hk hl)
  · intro i j
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact rowCol (i,k) (l,j) v hk hl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    have l := (cell i).bounds z hv
    have r := (cell j).bounds z hv'
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l r
    exact ne (Prod.ext (directSameIndex rows (by omega) (by omega)) (directSameIndex cols (by omega) (by omega)))
  · intro i
    obtain ⟨tied, ⟨u, uf, ua⟩, ⟨v, vf, vb⟩⟩ := (cell i).joins
    exact ⟨tied, ⟨u, uf, Set.mem_iUnion.mpr ⟨i.2, ua⟩⟩,
      ⟨v, vf, Set.mem_iUnion.mpr ⟨i.1, vb⟩⟩⟩
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
    have l := (cell i).bounds z hv
    have r := (cell (j,k)).rowSpan z hk
    dsimp only at r
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
    exact ne (directSameIndex rows (by omega) (by omega))
  intro i j ne
  refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨z, rfl⟩ := (cell i).ordinary hv
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
  have l := (cell i).bounds z hv
  have r := (cell (k,j)).colSpan z hk
  dsimp only at r
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
  exact ne (directSameIndex cols (by omega) (by omega))

end

section

theorem directTiledClique : DirectTiledClique := directTiledClique_of_cells extendTile neighbors chain directCrissCross

end

theorem directQuiet : DirectQuiet := directQuiet_of_plot plot

end GroupOptimization.GeneralDeltaIP.Paper.S3

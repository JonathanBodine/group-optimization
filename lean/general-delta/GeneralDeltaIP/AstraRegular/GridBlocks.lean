import GeneralDeltaIP.AstraRegular.GridDep

/-! # Independent circuits ordered through one-dimensional overlaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Compression


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B I : Set E} {f : E}

theorem choose_mark (ne : A.Nonempty) (small : overlap U A B ≤ 1) :
    ∃ I ⊆ A, ∃ f ∈ A, rk U (B ∪ I) = rk U B + rk U I ∧ rk U (insert f I) = rk U A := by
  obtain ⟨I,sub,_,eq,ind⟩ := rank_extend U B A
  have free := Capacity.card U I
  have bd := Capacity.subadd U B I
  rw [Set.union_comm B A] at eq
  unfold overlap at small
  obtain ⟨J,js,_,span,dim⟩ := rank_extend U I A
  rw [Set.union_eq_self_of_subset_left sub] at span
  have one : J.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨f,hf,only⟩ : ∃ f ∈ A, J ⊆ {f} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
    · exact ⟨ne.choose,ne.choose_spec,Set.empty_subset _⟩
    exact ⟨f,js hf,fun _ hi ↦ one hi hf⟩
  refine ⟨I,sub,f,hf,by omega,le_antisymm (Linking.mono U (Set.insert_subset hf sub)) ?_⟩
  rw [← span]
  exact Linking.mono U (Set.union_subset (Set.subset_insert _ _)
    (only.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pin_keep (ind : rk U (B ∪ I) = rk U B + rk U I) {X : Set E} (sub : X ⊆ B) :
    rk (center U I) X = rk U X := by
  have := rank_gain U I sub
  have := Capacity.subadd U X I
  have := Outside.pin_rank U I X
  omega

theorem pin_read (sub : I ⊆ A) (hf : f ∈ A) (span : rk U (insert f I) = rk U A)
    (Y : Set E) : rk (center U I) (insert f Y) + rk U I = rk U (A ∪ Y) := by
  rw [Outside.pin_rank, Set.insert_union, Set.union_comm Y, ← Set.insert_union]
  have incl := Set.insert_subset hf sub
  have := rank_gain U Y incl
  exact le_antisymm (Linking.mono U (Set.union_subset_union_left Y incl)) (by omega)

end Compression

end

section

namespace Compression

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T C : Set E}

theorem retained (U : Space 𝕜 E) (sub : S ⊆ T) : rk (free U Tᶜ) S = rk U S := by
  have diff : S \ Tᶜ = S := by ext i; simp; exact fun h ↦ sub h
  have empty : S ∩ Tᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (sub h.1)
  rw [freeRank,diff,empty,Set.ncard_empty,add_zero]

theorem circuit_sub (h : Circuit (free U Tᶜ) C) : C ⊆ T := by
  by_contra miss
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp miss
  have ss : C \ Tᶜ ⊂ C := ⟨Set.sdiff_subset,fun inc ↦ (inc hi).2 out⟩
  have dep := h.dep
  have ind := h.minimal _ ss
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard C Tᶜ
  rw [freeRank] at dep
  have keep : C \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  rw [retained U keep] at ind
  omega

theorem nullity_univ (U : Space 𝕜 E) (B : Set E) :
    nullity U B ≤ nullity U Set.univ := by
  have rank := Capacity.subadd U B (Set.univ \ B)
  rw [Set.union_sdiff_cancel (Set.subset_univ B)] at rank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard Set.univ B
  rw [Set.univ_inter] at count
  have := Capacity.card U (Set.univ \ B)
  unfold nullity
  omega

end Compression

open Compression

theorem compressMark : CompressMark 𝕜 := by
  intro E _ n U A B omitBoth ne _ small
  obtain ⟨I,sub,f,hf,ind,span⟩ := choose_mark ne small
  let V := free (center U I) (insert f B)ᶜ
  have keep (X : Set E) (sx : X ⊆ B) : rk V X = rk U X :=
    (retained _ (sx.trans (Set.subset_insert f B))).trans (pin_keep ind sx)
  have read (Y : Set E) (sy : Y ⊆ B) :
      rk V (insert f Y) + rk U I = rk U (A ∪ Y) := by
    rw [show rk V (insert f Y) = rk (center U I) (insert f Y) from
      retained _ (Set.insert_subset_insert sy)]
    exact pin_read sub hf span Y
  refine ⟨V,f,(paddedExclusion n _ _ (paddedExclusion n U I omitBoth).1).2,
    ⟨hf,keep,?_,?_⟩,?_⟩
  · intro X sx Y sy
    have l := read Y sy
    have r := read (X ∪ Y) (Set.union_subset sx sy)
    have comm : X ∪ (A ∪ Y) = A ∪ (X ∪ Y) := Set.union_left_comm _ _ _
    unfold overlap
    rw [keep X sx, Set.union_insert, comm]
    omega
  · intro C circuit avoid i hi
    exact (Set.mem_insert_iff.mp (circuit_sub circuit hi)).resolve_left
      (fun eq ↦ avoid (eq ▸ hi))
  · have eq : nullity U B = nullity V B := by
      unfold nullity
      rw [keep B Set.Subset.rfl]
    rw [nullity_univ]
    have := nullity_add_dual_rank V B
    omega

end

section

variable {E : Type} {U V : Space 𝕜 E} {A B X D : Set E} {e f : E} {C : ℕ → Set E} {d j : ℕ}

theorem Compresses.lift (h : Compresses U V A B f) (c : Circuit V X) (avoid : f ∉ X) :
    Circuit U X := by
  have sub := h.off X c avoid
  refine ⟨by rw [← h.keep X sub]; exact c.dep,fun Y hy ↦ ?_⟩
  rw [← h.keep Y (hy.1.trans sub)]
  exact c.minimal Y hy

def appendAt (C : ℕ → Set E) (d : ℕ) (D : Set E) : ℕ → Set E :=
  fun i ↦ if i < d then C i else D

theorem early_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) 0 j = band C 0 j := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩

theorem late_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) j (d+1) = D ∪ band C j d := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    by_cases lt : i < d
    · exact Or.inr ⟨i,lo,lt,by simpa [appendAt,lt] using hx⟩
    · exact Or.inl (by simpa [appendAt,lt] using hx)
  · rintro (hx|⟨i,lo,hi,hx⟩)
    · exact ⟨d,h,Nat.lt_succ_self d,by simpa [appendAt] using hx⟩
    · exact ⟨i,lo,Nat.lt_succ_of_lt hi,by simpa [appendAt,hi] using hx⟩

theorem appendMarked : AppendMarked 𝕜 := by
  intro E _ U V C D B e f d old circ avoid dis h
  have sub (i) (hi : i < d) := h.off _ (old.circuit i hi) (old.avoid i hi)
  have sep (i) (hi : i < d) : Disjoint D (C i) :=
    dis.mono (Set.subset_insert _ _) (sub i hi)
  have inside {a b : ℕ} (hb : b ≤ d) : band C a b ⊆ B := by
    rintro x ⟨i,_,hi,hx⟩
    exact sub i (hi.trans_le hb) hx
  refine ⟨appendAt C d D,?_,?_,?_,?_⟩
  · intro i hi
    unfold appendAt
    split
    · exact h.lift (old.circuit i ‹_›) (old.avoid i ‹_›)
    · exact circ
  · intro i hi j hj neq
    unfold appendAt
    split <;> split
    · exact old.apart i ‹_› j ‹_› neq
    · exact (sep i ‹_›).symm
    · exact sep j ‹_›
    · omega
  · intro i _
    unfold appendAt
    split
    · exact fun he ↦ Set.disjoint_left.mp dis (Set.mem_insert _ _) (sub i ‹_› he)
    · exact avoid
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · have le : j ≤ d := Nat.le_of_lt_succ lt
      rw [early_band C D le,late_band C D le,← Set.insert_union,
        ← h.read _ (inside le) _ (inside le_rfl)]
      exact old.split j le
    · rw [band_nil _ le_rfl,show insert e (∅ : Set E) = {e} by ext; simp]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans_eq (Set.ncard_singleton _))

end

section

theorem orderedCircuits [Fintype 𝕜] : OrderedCircuits 𝕜 := by
  intro n d hn
  induction d with
  | zero =>
    refine ⟨0,fun U e _ _ ↦ ⟨fun _ ↦ ∅,by
      refine ⟨by simp,by simp,by simp,?_⟩
      intro j hj
      rw [band_nil _ (Nat.zero_le _)]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans (by simp))⟩⟩
  | succ d ih =>
    obtain ⟨a,prev⟩ := ih
    obtain ⟨k,hk,sparse⟩ := sparseSuffix (𝕜 := 𝕜) n a hn
    obtain ⟨r,select⟩ := selectCircuit (𝕜 := 𝕜) n k hn hk
    refine ⟨max r (4*(a+1)),?_⟩
    intro E _ U e exc big
    obtain ⟨C,circ,avoid,low,small⟩ := select U e exc (le_of_max_le_left big)
    obtain ⟨B,dis,large,thin⟩ := sparse U (insert e C) exc (le_of_max_le_right big) low small
    obtain ⟨V,f,omits,h,wide⟩ :=
      compressMark n U (insert e C) B exc (Set.insert_nonempty _ _) dis thin
    obtain ⟨L,list⟩ := prev V f omits (large.trans wide)
    exact appendMarked U V L C B e f d list circ avoid dis h

end

section

namespace Extract


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {m : ℕ} {X Y Z : Set E}

def later (D : Fin m → Set E) (i : Fin m) : Set E :=
  {x | ∃ j, i < j ∧ x ∈ D j}

theorem prepend (h : overlap U X (Y ∪ Z) = 0) (s : overlap U Y Z = 0) :
    overlap U Y (X ∪ Z) = 0 := by
  rw [overlap_zero_iff] at h s ⊢
  rw [Set.union_left_comm,h,s]
  have := Capacity.subadd U X Z
  have big := Capacity.subadd U Y (X ∪ Z)
  rw [Set.union_left_comm,h,s] at big
  omega

/-- If each block is skew to those that follow it, insert the earlier blocks
one by one, retaining trivial overlap with the chosen block. -/
theorem others (D : Fin m → Set E) (sep : ∀ i, overlap U (D i) (later D i) = 0)
    (i : Fin m) (S : Set E) (sub : ∀ x ∈ S, ∃ j, j ≠ i ∧ x ∈ D j) :
    overlap U (D i) S = 0 := by
  let rest := fun k : ℕ ↦ {x | ∃ j : Fin m, k ≤ j.val ∧ j ≠ i ∧ x ∈ D j}
  have walk (d : ℕ) (hd : d ≤ i.val) : overlap U (D i) (rest (i.val-d)) = 0 := by
    induction d with
    | zero =>
      refine Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl ?_).trans_eq (sep i))
      rintro x ⟨j,hj,ne,hx⟩
      exact ⟨j,by omega,hx⟩
    | succ d ih =>
      let j : Fin m := ⟨i.val-(d+1),by omega⟩
      have je : j.val = i.val-(d+1) := rfl
      have ji : j < i := by omega
      have tail : D i ∪ rest (i.val-d) ⊆ later D j := by
        rintro x (hx|⟨l,hl,_,hx⟩)
        · exact ⟨i,ji,hx⟩
        exact ⟨l,by omega,hx⟩
      have start := Nat.eq_zero_of_le_zero
        ((overlap_mono U Set.Subset.rfl tail).trans_eq (sep j))
      have less : rest (i.val-(d+1)) ⊆ D j ∪ rest (i.val-d) := by
        rintro x ⟨l,hl,ne,hx⟩
        by_cases eq : l = j
        · exact .inl (eq ▸ hx)
        exact .inr ⟨l,by omega,ne,hx⟩
      exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl less).trans_eq
        (prepend start (ih (by omega))))
  have inc : S ⊆ rest (i.val-i.val) := by
    intro x hx
    obtain ⟨j,ne,mem⟩ := sub x hx
    exact ⟨j,by omega,ne,mem⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inc).trans_eq (walk _ le_rfl))

theorem inside (A : Set E) (c : Circuit U X) :
    ∃ S ⊆ X, Circuit (center U A) S := by
  let F := {S | S ⊆ X ∧ rk (center U A) S < S.ncard}
  have dep : X ∈ F := by
    have := Outside.pin_rank U A X
    have := Capacity.subadd U X A
    have := c.dep
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨S,⟨sub,lt⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,dep⟩
  refine ⟨S,sub,lt,fun T strict ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt (fun h ↦ (Set.ncard_lt_ncard strict).not_ge
    (least T ⟨strict.1.trans sub,h⟩))

theorem collect (A : Set E) (D : Fin m → Set E) (circ : ∀ i, Circuit U (D i))
    (apart : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (off : ∀ i, Disjoint A (D i))
    (sep : ∀ i, overlap (center U A) (D i) (later D i) = 0)
    (price : overlap U A (⋃₀ Set.range D) ≤ 1) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P := by
  choose S sub cyc using fun i ↦ inside A (circ i)
  have pair (i j : Fin m) (ne : i ≠ j) : Disjoint (S i) (S j) :=
    (apart i j ne).mono (sub i) (sub j)
  have inj : Function.Injective S := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (cyc i).nonempty
    exact Set.disjoint_left.mp (pair i j ne) hx (eq ▸ hx)
  refine ⟨Set.range S,by rw [Set.ncard_range_of_injective inj,Nat.card_fin],
    ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (cyc i).nonempty
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact pair i j (fun eq ↦ ne (congrArg S eq))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨_,⟨i,rfl⟩,hi⟩
    exact Set.disjoint_left.mp (off i) hx (sub i hi)
  · rintro _ ⟨i,rfl⟩
    exact cyc i
  · rintro _ ⟨i,rfl⟩
    refine Nat.eq_zero_of_le_zero ((Capacity.mono_left _ _ (sub i)).trans_eq
      (others D sep i _ ?_))
    rintro x ⟨_,⟨⟨j,rfl⟩,ne⟩,hx⟩
    exact ⟨j,fun eq ↦ ne (congrArg S eq),sub j hx⟩
  · refine (overlap_mono U Set.Subset.rfl ?_).trans price
    rintro x ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨D i,⟨i,rfl⟩,sub i hi⟩

end Extract

end

section

namespace Extract

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {m d : ℕ} {C : ℕ → Set E} {e : E}

theorem split (h : Ordered U C e d) (i : ℕ) (hi : i ≤ d) :
    overlap U (band C 0 i) (band C i d) ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_insert _ _)).trans (h.split _ hi)

/-- With no interaction at distance m, take every m-th circuit. -/
theorem spaced (h : Ordered U C e d) (pos : 1 ≤ m) (size : d = 1 + (m-1)*m)
    (far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U ∅ P := by
  let D := fun i : Fin m ↦ C (i.val*m)
  have top (i : Fin m) : i.val*m < d := by
    have := Nat.mul_le_mul_right m (show i.val ≤ m-1 by omega)
    omega
  refine collect ∅ D (fun i ↦ h.circuit _ (top i)) ?_ (fun _ ↦ disjoint_bot_left) ?_ ?_
  · intro i j ne
    apply h.apart _ (top i) _ (top j)
    exact fun eq ↦ ne (Fin.ext (Nat.eq_of_mul_eq_mul_right pos eq))
  · intro i
    have tail : later D i ⊆ band C (i.val*m+m) d := by
      rintro x ⟨j,gt,hx⟩
      have step := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from gt)
      rw [Nat.succ_mul] at step
      exact ⟨_,step,top j,hx⟩
    have zero : overlap U (D i) (later D i) = 0 :=
      Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl tail).trans_eq (far _ (top i)))
    have pin := overlap_pin U (D i) (later D i) ∅
    rw [Set.empty_union,zero] at pin
    omega
  rw [overlap_comm]
  exact (overlap_right _ _ _).trans ((rank_empty U).le.trans (Nat.zero_le _))

/-- If C i sees the distant tail, it uses up the one dimension of every
intervening cut. Pinning C i leaves the next m circuits mutually skew. -/
theorem consecutive (h : Ordered U C e d) {i : ℕ} (hi : i < d)
    (hit : overlap U (C i) (band C (i+m) d) ≠ 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U (C i) P := by
  have top : i+m < d := by
    by_contra! le
    rw [band_nil C le] at hit
    exact hit (Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty U)))
  let idx := fun j : Fin m ↦ i+1+j.val
  let D := fun j ↦ C (idx j)
  have bounds (j : Fin m) : i < idx j ∧ idx j ≤ i+m := by unfold idx; omega
  have inside (j) : idx j < d := (bounds j).2.trans_lt top
  refine collect (C i) D (fun j ↦ h.circuit _ (inside j)) ?_ ?_ ?_ ?_
  · intro j k ne
    apply h.apart _ (inside j) _ (inside k)
    unfold idx
    omega
  · exact fun j ↦ h.apart _ hi _ (inside j) (bounds j).1.ne
  · intro j
    by_cases last : i+m ≤ idx j
    · have nil : later D j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨k,gt,_⟩
        have := (bounds k).2
        unfold idx at last this
        omega
      rw [nil]
      exact Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty _))
    let b := idx j + 1
    have between : b ≤ i+m := by unfold b; omega
    have lo := (bounds j).1
    have left : C i ∪ D j ⊆ band C 0 b :=
      Set.union_subset (in_band (Nat.zero_le _) (lo.trans (Nat.lt_succ_self _)))
        (in_band (Nat.zero_le _) (Nat.lt_succ_self _))
    have right : later D j ⊆ band C b d := by
      rintro x ⟨k,gt,hx⟩
      exact ⟨idx k,by unfold b idx; omega,inside k,hx⟩
    have upper := (overlap_mono U left Set.Subset.rfl).trans
      (split h b (between.trans top.le))
    have lower := overlap_mono U (show C i ⊆ C i from Set.Subset.rfl)
      (band_subset (C := C) (b := d) between le_rfl)
    have pin := overlap_pin U (D j) (band C b d) (C i)
    exact Nat.eq_zero_of_le_zero
      ((overlap_mono (center U (C i)) Set.Subset.rfl right).trans (by omega))
  · have right : ⋃₀ Set.range D ⊆ band C (i+1) d := by
      rintro x ⟨_,⟨j,rfl⟩,hx⟩
      exact ⟨_,(bounds j).1,inside j,hx⟩
    exact (overlap_mono U (in_band (Nat.zero_le _) (Nat.lt_succ_self i)) right).trans
      (split h (i+1) hi)

end Extract

theorem extractBlocks : ExtractBlocks 𝕜 := by
  intro E _ U C e m pos h
  let d := 1 + (m-1)*m
  by_cases far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0
  · exact ⟨∅,Extract.spaced h pos rfl far⟩
  push Not at far
  obtain ⟨i,hi,hit⟩ := far
  exact ⟨C i,Extract.consecutive h hi hit⟩

end

section

namespace Blocks


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C D : Set E} {P : Set (Set E)}

private theorem restore (U : Space 𝕜 E) (A S : Set E) :
    rk U S = rk (center U A) S + overlap U A S := by
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have := Capacity.subadd U A S
  unfold overlap
  omega

private theorem additive (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    {X Y : Set E} (sx : X ⊆ C) (sy : Y ⊆ D) :
    rk (center U A) (X ∪ Y) = rk (center U A) X + rk (center U A) Y := by
  apply (overlap_zero_iff _ _ _).mp
  have sub : D ⊆ ⋃₀ (P \ {C}) := Set.subset_sUnion_of_mem ⟨d,ne.symm⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ sx (sy.trans sub)).trans_eq (h.skew C c))

/-- If the second block is incomplete, the union is independent. -/
private theorem partial_rank (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) {S : Set E} (sub : S ⊆ C ∪ D) (miss : ¬ D ⊆ S) :
    rk U S = S.ncard := by
  have left : rk U (S ∩ C) = (S ∩ C).ncard := by
    rcases eq_or_ne (S ∩ C) C with eq | neq
    · rw [eq, restore U A C, hc, (h.circuit C c).card_eq]
    have strict : S ∩ C ⊂ C := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,neq⟩
    have := (h.circuit C c).minimal _ strict
    have := restore U A (S ∩ C)
    have := Capacity.card U (S ∩ C)
    omega
  have right := (h.circuit D d).minimal (S ∩ D)
    ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
  have dis : Disjoint (S ∩ C) (S ∩ D) :=
    (h.apart C c D d ne).mono Set.inter_subset_right Set.inter_subset_right
  have split : S ∩ C ∪ S ∩ D = S := by
    rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left sub]
  have sum := h.additive c d ne (X := S ∩ C) (Y := S ∩ D)
    Set.inter_subset_right Set.inter_subset_right
  have count := Set.ncard_union_eq dis
  rw [split] at sum count
  have := restore U A (S ∩ C)
  have := restore U A S
  have := overlap_mono U (Set.Subset.rfl (s := A)) (Set.inter_subset_left (s := S) (t := C))
  have := Capacity.card U S
  omega

theorem pair_pos (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) (hd : overlap U A D = 1) : Circuit U (C ∪ D) := by
  constructor
  · have sub : C ∪ D ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
    have cost := (overlap_mono U Set.Subset.rfl sub).trans h.price
    rw [restore U A, h.additive c d ne Set.Subset.rfl Set.Subset.rfl,
      Set.ncard_union_eq (h.apart C c D d ne), (h.circuit C c).card_eq, (h.circuit D d).card_eq]
    omega
  intro S ss
  by_cases full : D ⊆ S
  · exact h.partial_rank d c ne.symm hd (ss.1.trans (Set.union_comm _ _).subset)
      (fun le ↦ ss.2 (Set.union_subset le full))
  exact h.partial_rank c d ne hc ss.1 full

end Blocks

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A : Set E} {P Q : Set (Set E)}

theorem Blocks.subset (h : Blocks U A P) (sub : Q ⊆ P) : Blocks U A Q := by
  have incl := Set.sUnion_mono sub
  refine ⟨⟨fun C c ↦ h.nonempty C (sub c),
    fun C c D d ↦ h.apart C (sub c) D (sub d)⟩, h.outside.mono_right incl,
    fun C c ↦ h.circuit C (sub c), ?_, (overlap_mono _ Set.Subset.rfl incl).trans h.price⟩
  intro C c
  have le : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ Set.Subset.rfl le).trans_eq (h.skew C (sub c)))

theorem levelBlocks : LevelBlocks 𝕜 := by
  intro E _ U A P d h many
  let Z := {C : Set E | overlap U A C = 0}
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard P Z
  by_cases enough : d ≤ (P ∩ Z).ncard
  · obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq enough
    have inside := sub.trans Set.inter_subset_left
    exact ⟨Q,inside,card,h.subset inside,0,by decide,fun _ m ↦ (sub m).2⟩
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq (show d ≤ (P \ Z).ncard by omega)
  have inside := sub.trans Set.sdiff_subset
  refine ⟨Q,inside,card,h.subset inside,1,le_rfl,?_⟩
  intro C c
  have pos : overlap U A C ≠ 0 := (sub c).2
  have le := (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem (inside c))).trans h.price
  omega

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

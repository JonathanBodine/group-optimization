import GeneralDeltaIP.Paper3.StrandsOrder

/-!
# Extracting circuits with additive ranks in a common contraction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type}

structure Pieces (P : Set (Set E)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  apart : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

/-- Each block has trivial intersection with the span of all others. -/
def Skew (U : Rank E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, overlap U C (⋃₀ (P \ {C})) = 0

/-- The blocks are circuits in the quotient by A, with mutually independent spans. -/
structure Blocks (U : Rank E) (A : Set E) (P : Set (Set E)) : Prop extends Pieces P where
  outside : Disjoint A (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit (center U A) C
  skew : Skew (center U A) P
  price : overlap U A (⋃₀ P) ≤ 1

def LevelBlocks : Prop :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (A : Set E) (P : Set (Set E)) (d : ℕ),
    Blocks U A P → 2*d ≤ P.ncard + 1 →
    ∃ Q ⊆ P, Q.ncard = d ∧ Blocks U A Q ∧
      ∃ ε : ℕ, ε ≤ 1 ∧ ∀ C ∈ Q, overlap U A C = ε

namespace Extract

variable {E : Type} [Fintype E] {U : Rank E} {m : ℕ} {X Y Z : Set E}

def later (D : Fin m → Set E) (i : Fin m) : Set E :=
  {x | ∃ j, i < j ∧ x ∈ D j}

theorem prepend (h : overlap U X (Y ∪ Z) = 0) (s : overlap U Y Z = 0) :
    overlap U Y (X ∪ Z) = 0 := by
  rw [overlap_zero_iff] at h s ⊢
  rw [Set.union_left_comm,h,s]
  have := Rank.add U X Z
  have big := Rank.add U Y (X ∪ Z)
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
    have := pin_rank U A X
    have := Rank.add U X A
    have := c.dep
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨S,⟨sub,lt⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,dep⟩
  refine ⟨S,sub,lt,fun T strict ↦ le_antisymm (Rank.card _ _) ?_⟩
  exact le_of_not_gt (fun h ↦ (Set.ncard_lt_ncard strict).not_ge
    (least T ⟨strict.1.trans sub,h⟩))

theorem collect {G : Set E} (A : Set E) (D : Fin m → Set E) (circ : ∀ i, Circuit U (D i))
    (apart : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (off : ∀ i, Disjoint A (D i))
    (sep : ∀ i, overlap (center U A) (D i) (later D i) = 0)
    (inc : ∀ i, D i ⊆ G)
    (price : overlap U A (⋃₀ Set.range D) ≤ 1) :
    ∃ P : Set (Set E), P.ncard = m ∧ ⋃₀ P ⊆ G ∧ Blocks U A P := by
  choose S sub cyc using fun i ↦ inside A (circ i)
  have pair (i j : Fin m) (ne : i ≠ j) : Disjoint (S i) (S j) :=
    (apart i j ne).mono (sub i) (sub j)
  have inj : Function.Injective S := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (cyc i).nonempty
    exact Set.disjoint_left.mp (pair i j ne) hx (eq ▸ hx)
  refine ⟨Set.range S,by rw [Set.ncard_range_of_injective inj,Nat.card_fin],?_,
    ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨_,⟨i,rfl⟩,hx⟩
    exact inc i (sub i hx)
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
    refine Nat.eq_zero_of_le_zero ((mono_left _ _ (sub i)).trans_eq
      (others D sep i _ ?_))
    rintro x ⟨_,⟨⟨j,rfl⟩,ne⟩,hx⟩
    exact ⟨j,fun eq ↦ ne (congrArg S eq),sub j hx⟩
  · refine (overlap_mono U Set.Subset.rfl ?_).trans price
    rintro x ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨D i,⟨i,rfl⟩,sub i hi⟩

end Extract

variable {G : Set E}

namespace Extract

variable {E : Type} [Fintype E] {U : Rank E} {m d : ℕ} {C : ℕ → Set E} {e : E} {G : Set E}

theorem split (h : Ordered U C e d) (i : ℕ) (hi : i ≤ d) :
    overlap U (band C 0 i) (band C i d) ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_insert _ _)).trans (h.split _ hi)

/-- With no interaction at distance m, take every m-th circuit. -/
theorem spaced (h : Ordered U C e d) (inc : ∀ i < d, C i ⊆ G) (pos : 1 ≤ m) (size : d = 1 + (m-1)*m)
    (far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ ⋃₀ P ⊆ G ∧ Blocks U ∅ P := by
  let D := fun i : Fin m ↦ C (i.val*m)
  have top (i : Fin m) : i.val*m < d := by
    have := Nat.mul_le_mul_right m (show i.val ≤ m-1 by omega)
    omega
  refine collect ∅ D (fun i ↦ h.circuit _ (top i)) ?_ (fun _ ↦ disjoint_bot_left) ?_ (fun i ↦ inc _ (top i)) ?_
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
theorem consecutive (h : Ordered U C e d) (inc : ∀ j < d, C j ⊆ G) {i : ℕ} (hi : i < d)
    (hit : overlap U (C i) (band C (i+m) d) ≠ 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ ⋃₀ P ⊆ G ∧ Blocks U (C i) P := by
  have top : i+m < d := by
    by_contra! le
    rw [band_nil C le] at hit
    exact hit (Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty U)))
  let idx := fun j : Fin m ↦ i+1+j.val
  let D := fun j ↦ C (idx j)
  have bounds (j : Fin m) : i < idx j ∧ idx j ≤ i+m := by unfold idx; omega
  have inside (j) : idx j < d := (bounds j).2.trans_lt top
  refine collect (C i) D (fun j ↦ h.circuit _ (inside j)) ?_ ?_ ?_ (fun j ↦ inc _ (inside j)) ?_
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

theorem extractBlocks [Fintype E] {U : Rank E} {C : ℕ → Set E} {e : E} {m : ℕ}
    (pos : 1 ≤ m) (h : Ordered U C e (1 + (m-1)*m))
    (inc : ∀ i < 1 + (m-1)*m, C i ⊆ G) :
    ∃ A : Set E, ∃ P : Set (Set E), P.ncard = m ∧ ⋃₀ P ⊆ G ∧ Blocks U A P := by
  let d := 1 + (m-1)*m
  by_cases far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0
  · exact ⟨∅,Extract.spaced h inc pos rfl far⟩
  push Not at far
  obtain ⟨i,hi,hit⟩ := far
  exact ⟨C i,Extract.consecutive h inc hi hit⟩

section

variable {E : Type} [Fintype E] {U : Rank E} {A : Set E} {P Q : Set (Set E)}

theorem Blocks.subset (h : Blocks U A P) (sub : Q ⊆ P) : Blocks U A Q := by
  have incl := Set.sUnion_mono sub
  refine ⟨⟨fun C c ↦ h.nonempty C (sub c),
    fun C c D d ↦ h.apart C (sub c) D (sub d)⟩, h.outside.mono_right incl,
    fun C c ↦ h.circuit C (sub c), ?_, (overlap_mono _ Set.Subset.rfl incl).trans h.price⟩
  intro C c
  have le : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ Set.Subset.rfl le).trans_eq (h.skew C (sub c)))

theorem levelBlocks : LevelBlocks := by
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

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3

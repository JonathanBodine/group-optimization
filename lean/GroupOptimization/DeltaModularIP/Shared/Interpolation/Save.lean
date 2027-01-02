import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairIdentify
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupNested

/-! # Binary edits on selected rows and columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def fits (f : J → Bits I) (D : Set J) (C : Set I) (V : Space I) :=
  ∀ j ∈ D, ∃ x ∈ V, size C (f j - x) ≤ 2

def cost (f : J → Bits I) (D : Set J) (C : Set I) (k : ℕ) :=
  ∃ V : Space I, finrank (ZMod 2) V ≤ k ∧ fits f D C V

def codes (v : Fin k → Bits I) := Submodule.span (ZMod 2) (Set.range v)

def changes (v w : Fin k → Bits I) := {i | ∃ j, v j i ≠ w j i}

def samples (k : ℕ) := 3 * 2^k

def rowTree (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => 1 + (samples k * 2^k) * rowTree k r

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Local witnesses by changing one generator column at a time -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Binary Function
open scoped Classical

private theorem agree_codes {I : Type} {k : ℕ} {v w : Fin k → Bits I} {A : Set I}
    (miss : ¬ (A ∩ changes v w).Nonempty) {y : Bits I} (hy : y ∈ codes w) :
    ∃ x ∈ codes v, ∀ i ∈ A, x i = y i := by
  let p := restrictCoords (ZMod 2) A
  have agree : p ∘ v = p ∘ w := by
    funext j i
    exact Classical.byContradiction fun ne ↦ miss ⟨i.val, i.property, j, ne⟩
  have same : (codes v).map p = (codes w).map p := by
    rw [codes, codes, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp, agree]
  have hit : p y ∈ (codes v).map p := same.symm ▸
    (show p y ∈ (codes w).map p from ⟨y, hy, rfl⟩)
  obtain ⟨x, hx, eq⟩ := hit
  exact ⟨x, hx, fun i hi ↦ congrFun eq ⟨i, hi⟩⟩

theorem failedRow_of_rank (cr : (
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (k : ℕ) (v : Fin k → Bits I),
      finrank (ZMod 2) (codes v) ≤ k ∧ Fintype.card (codes v) ≤ 2^k)) (ub : (
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
      (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b)) :
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ) (v : Fin k → Bits I), ¬ cost f D C k →
      ∃ j ∈ D, ∃ A ⊆ C, A.ncard ≤ samples k ∧
        ∀ w : Fin k → Bits I, fits f {j} C (codes w) → (A ∩ changes v w).Nonempty := by
  intro I J _ _ f D C k v bad
  have fail : ¬ fits f D C (codes v) := fun fit ↦ bad ⟨_, (cr k v).1, fit⟩
  unfold fits at fail
  push Not at fail
  obtain ⟨j, hj, far⟩ := fail
  have pick (x : codes v) : ∃ B ⊆ support (f j - x.val) ∩ C, B.ncard = 3 :=
    Set.exists_subset_card_eq (far x.val x.property)
  choose F sub card using pick
  let A := ⋃ x ∈ (Set.univ : Set (codes v)), F x
  have inc (x : codes v) : F x ⊆ A :=
    Set.subset_iUnion₂_of_subset x (Set.mem_univ x) Set.Subset.rfl
  refine ⟨j, hj, A, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun x _ ↦ (sub x).trans Set.inter_subset_right
  · have count := ub Set.univ F 3 (fun x _ ↦ (card x).le)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, mul_comm] at count
    exact count.trans (Nat.mul_le_mul_left 3 (cr k v).2)
  intro w fit
  obtain ⟨y, hy, few⟩ := fit j rfl
  by_contra miss
  obtain ⟨x, hx, agree⟩ := agree_codes miss hy
  let u : codes v := ⟨x, hx⟩
  have le : F u ⊆ support (f j - y) ∩ C := by
    intro i hi
    obtain ⟨nz, inside⟩ := sub u hi
    refine ⟨?_, inside⟩
    change f j i - y i ≠ 0
    rw [← agree i (inc u hi)]
    exact nz
  have impossible := (Set.ncard_le_ncard le).trans few
  rw [card] at impossible
  omega

theorem localWitness_of_failure (h : (
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ) (v : Fin k → Bits I), ¬ cost f D C k →
      ∃ j ∈ D, ∃ A ⊆ C, A.ncard ≤ samples k ∧
        ∀ w : Fin k → Bits I, fits f {j} C (codes w) → (A ∩ changes v w).Nonempty)) (ub : (
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
      (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b)) :
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ), ¬ cost f D C k → ∀ r (v : Fin k → Bits I),
      ∃ R ⊆ D, R.ncard ≤ rowTree k r ∧
        ∀ w : Fin k → Bits I, (changes v w).ncard ≤ r → ¬ fits f R C (codes w) := by
  intro I J _ _ f D C k bad r
  induction r with
  | zero =>
    intro v
    obtain ⟨j, hj, A, _, _, detect⟩ := h f D C k v bad
    refine ⟨{j}, Set.singleton_subset_iff.mpr hj, by simp [rowTree], ?_⟩
    intro w few fit
    obtain ⟨i, _, change⟩ := detect w fit
    exact ((Set.ncard_pos (changes v w).toFinite).mpr ⟨i, change⟩).not_ge few
  | succ r ih =>
    intro v
    obtain ⟨j, hj, A, _, small, detect⟩ := h f D C k v bad
    let L := ↥A × (Fin k → ZMod 2)
    let next (a : L) (b : Fin k) (i : I) := if i = a.1.val then a.2 b else v b i
    choose R sub bound fail using fun a : L ↦ ih (next a)
    let S := ⋃ a ∈ (Set.univ : Set L), R a
    have inc (a : L) : R a ⊆ S :=
      Set.subset_iUnion₂_of_subset a (Set.mem_univ a) Set.Subset.rfl
    refine ⟨insert j S, Set.insert_subset hj (Set.iUnion₂_subset fun a _ ↦ sub a), ?_, ?_⟩
    · have count : S.ncard ≤ (Set.univ : Set L).ncard * rowTree k r :=
        ub Set.univ R _ (fun a _ ↦ bound a)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at count
      have size : Fintype.card L ≤ samples k * 2^k := by
        unfold L
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact Nat.mul_le_mul_right _ small
      have enough := count.trans (Nat.mul_le_mul_right _ size)
      rw [rowTree, add_comm]
      exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right enough 1)
    intro w few fit
    have row : fits f {j} C (codes w) := fun t ht ↦ fit t (.inl ht)
    obtain ⟨i, hi, different⟩ := detect w row
    let a : L := (⟨i, hi⟩, fun b ↦ w b i)
    have same (b) : next a b i = w b i := ite_eq_left rfl
    have strict : changes (next a) w ⊂ changes v w := by
      constructor
      · rintro l ⟨b, diff⟩
        have ne : l ≠ i := fun eq ↦ diff (eq.symm ▸ same b)
        exact ⟨b, by simpa only [next, a, ite_eq_right ne] using diff⟩
      · intro rev
        obtain ⟨b, diff⟩ := rev different
        exact diff (same b)
    have lt := (Set.ncard_lt_ncard strict).trans_le few
    exact fail a w (Nat.le_of_lt_succ lt) fun t ht ↦ fit t (.inr (inc a ht))

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Extracting a uniformly bounded set of obstructing rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def far (f : J → Bits I) (C : Set I) (R : Set J) :=
  ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 4 < size C (f i - f j)

def covers (f : J → Bits I) (D : Set J) (C : Set I) (F : Set (Bits I)) :=
  ∀ i ∈ D, ∃ x ∈ F, size C (f i - x) ≤ 4

def rowBound (k : ℕ) := 2^k + 1 + (2^k+1)^k * rowTree k (6*k)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Separated rows and bases of their approximants -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Function Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {D : Set J} {C : Set I} {k : ℕ}

/-- Rows at distance more than four require distinct approximants. -/
private theorem far_card (sep : far f C D) (low : cost f D C k) : D.ncard ≤ 2^k := by
  obtain ⟨V,rank,near⟩ := low
  choose v mem close using fun i : D ↦ near i i.property
  let g : D → V := fun i ↦ ⟨v i,mem i⟩
  have inj : Injective g := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have same : v i = v j := congrArg Subtype.val eq
    have bound := (size_sub C _ _).trans (Nat.add_le_add (close i) (close j))
    rw [same,sub_sub_sub_cancel_right] at bound
    exact (sep i i.property j j.property ne).not_ge bound
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective g inj).trans
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) rank

theorem farOrCover :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (C : Set I) (k : ℕ),
      (∃ R ⊆ D, R.ncard ≤ 2^k+1 ∧ ¬ cost f R C k) ∨
      ∃ F : Set (Bits I), 0 ∈ F ∧ F.ncard ≤ 2^k+1 ∧ covers f D C F := by
  intro I J _ _ f D C k
  let F := {R | R ⊆ D ∧ far f C R}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,by simp [far]⟩
  obtain ⟨R,⟨sub,sep⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  by_cases small : R.ncard ≤ 2^k
  · right
    refine ⟨insert 0 (f '' R),Set.mem_insert _ _,?_,?_⟩
    · exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right
        (le_trans Set.ncard_image_le small) _)
    intro i hi
    by_cases hit : i ∈ R
    · exact ⟨_,Set.mem_insert_of_mem _ ⟨i,hit,rfl⟩,by simp [size]⟩
    by_contra miss
    have gap (j) (hj : j ∈ R) : 4 < size C (f i - f j) :=
      lt_of_not_ge fun h ↦ miss ⟨_,Set.mem_insert_of_mem _ ⟨j,hj,rfl⟩,h⟩
    have bigger : insert i R ∈ F := by
      refine ⟨Set.insert_subset hi sub,?_⟩
      rintro a (rfl|ha) b (rfl|hb) ne
      · exact (ne rfl).elim
      · exact gap b hb
      · have eq : support (f a - f b) = support (f b - f a) := by
          ext t
          simp [sub_eq_zero,ne_comm]
        unfold size
        rw [eq]
        exact gap a ha
      exact sep a ha b hb ne
    have le := best _ bigger
    rw [Set.ncard_insert_of_notMem hit] at le
    exact (Nat.lt_irrefl _) le
  obtain ⟨T,inside,count⟩ := Set.exists_subset_card_eq
    (show 2^k+1 ≤ R.ncard from lt_of_not_ge small)
  have sepT : far f C T := fun i hi j hj ↦ sep i (inside hi) j (inside hj)
  exact .inl ⟨T,inside.trans sub,count.le,fun ok ↦
    (Nat.lt_irrefl _) (count.symm.le.trans (far_card sepT ok))⟩

private theorem changes_bound {v w : Fin k → Bits I}
    (small : ∀ i, size Set.univ (v i - w i) ≤ 6) : (changes v w).ncard ≤ 6*k := by
  let P (i) := (support (v i - w i)).toFinset
  have card (i) (_ : i ∈ Finset.univ) : (P i).card ≤ 6 := by
    unfold P
    rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    simpa only [size,Set.inter_univ] using small i
  have sub : changes v w ⊆ (↑(Finset.univ.biUnion P) : Set I) := by
    rintro j ⟨i,ne⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Set.mem_toFinset.mpr (sub_ne_zero.mpr ne)⟩
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_coe_finset]
  simpa only [Finset.card_univ,Fintype.card_fin,mul_comm] using
    Finset.card_biUnion_le_card_mul Finset.univ P 6 card

theorem coverBasis :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ)
      (F : Set (Bits I)), 0 ∈ F → covers f D Set.univ F → cost f D Set.univ k →
      ∃ v w : Fin k → Bits I, (∀ j, v j ∈ F) ∧ (changes v w).ncard ≤ 6*k ∧
        fits f D Set.univ (codes w) := by
  rintro I J _ _ f D k F zero cover ⟨V,rank,fit⟩
  choose x mem close using fun i : D ↦ fit i i.property
  choose y inside near using fun i : D ↦ cover i i.property
  -- Select a basis among the approximants, and embed it into k positions.
  obtain ⟨K,g,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) x
  let _ : Finite K := Finite.of_injective g inj
  let _ := Fintype.ofFinite K
  have sub : Submodule.span (ZMod 2) (Set.range x) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  obtain ⟨p⟩ : Nonempty (K ↪ Fin k) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← finrank_span_eq_card ind,span]
    exact (Submodule.finrank_mono sub).trans rank
  let v := extend p (y ∘ g) (0 : Fin k → Bits I)
  let w := extend p (x ∘ g) (0 : Fin k → Bits I)
  have pad (i) (off : i ∉ Set.range p) : v i = 0 ∧ w i = 0 :=
    ⟨extend_apply' _ _ _ off,extend_apply' _ _ _ off⟩
  refine ⟨v,w,?_,changes_bound ?_,?_⟩
  · intro i
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show v (p j) = y (g j) from p.injective.extend_apply _ _ _]
      exact inside _
    rwa [(pad i hit).1]
  · intro i
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show v (p j) = y (g j) from p.injective.extend_apply _ _ _,
        show w (p j) = x (g j) from p.injective.extend_apply _ _ _]
      have bound := (size_sub Set.univ _ _).trans (Nat.add_le_add (close (g j)) (near (g j)))
      rwa [sub_sub_sub_cancel_left] at bound
    simp [(pad i hit).1,(pad i hit).2,size]
  have all : Submodule.span (ZMod 2) (Set.range x) ≤ codes w := by
    rw [← span]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,p.injective.extend_apply _ _ _⟩
  intro i hi
  exact ⟨x ⟨i,hi⟩,all (Submodule.subset_span (Set.mem_range_self _)),close ⟨i,hi⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Small submatrices certifying a failed rank edit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def truncate (f : J → Bits I) (R : Set J) (A : Set I) :=
  ∀ i ∉ A, 2*R.ncard < {a ∈ A | ∀ j ∈ R, f j i = f j a}.ncard

def columnBound (m : ℕ) := 2^m * (2*m+1)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Truncation and restoration of repeated columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Function
open scoped Classical

/-- Keep every small class, and enough representatives of each larger
class to outnumber all possible errors on the selected rows. -/
theorem truncateExists_of_union (ub : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
      (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J),
      ∃ A, truncate f R A ∧ A.ncard ≤ columnBound R.ncard := by
  intro I J _ _ f R
  let pattern : I → Bits R := fun i j ↦ f j i
  let b := 2 * R.ncard + 1
  have select (z : Bits R) : ∃ A ⊆ pattern ⁻¹' {z}, A.ncard ≤ b ∧
      (A = pattern ⁻¹' {z} ∨ A.ncard = b) := by
    by_cases small : (pattern ⁻¹' {z}).ncard ≤ b
    · exact ⟨_, Set.Subset.rfl, small, Or.inl rfl⟩
    obtain ⟨A, sub, card⟩ := Set.exists_subset_card_eq (le_of_not_ge small)
    exact ⟨A, sub, card.le, Or.inr card⟩
  choose keep sub few full using select
  let A := ⋃ z ∈ (Set.univ : Set (Bits R)), keep z
  have inside (z) : keep z ⊆ A := Set.subset_biUnion_of_mem (Set.mem_univ z)
  refine ⟨A, ?_, ?_⟩
  · intro i out
    have card : (keep (pattern i)).ncard = b := by
      rcases full (pattern i) with eq | eq
      · exact (out (inside _ (eq.symm ▸ (show i ∈ pattern ⁻¹' {pattern i} from rfl)))).elim
      exact eq
    apply lt_of_lt_of_le (show 2*R.ncard < (keep (pattern i)).ncard by rw [card]; exact Nat.lt_succ_self _)
    refine Set.ncard_le_ncard ?_
    intro a ha
    have same : pattern a = pattern i := sub _ ha
    exact ⟨inside _ ha, fun j hj ↦ congrFun same.symm ⟨j, hj⟩⟩
  have count := ub Set.univ keep b (fun i _ ↦ few i)
  have card : (Set.univ : Set (Bits R)).ncard = 2^R.ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [card] at count
  exact count

/-- Outside the retained columns, read from a representative on which
all approximants are correct. A common coordinate map preserves the rank bound. -/
theorem restoreColumns_of_union (ub : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
      (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (R : Set J) (A : Set I) (k : ℕ),
      truncate f R A → cost f R A k → cost f R Set.univ k := by
  rintro I J _ _ f R A k trunc ⟨V, rank, fitsV⟩
  choose! x mem close using fitsV
  let errors := fun j ↦ support (f j - x j) ∩ A
  let bad := ⋃ j ∈ R, errors j
  have few : bad.ncard ≤ 2 * R.ncard := by
    rw [mul_comm]
    exact ub R errors 2 close
  have select (i : I) : ∃ a, (i ∈ A → a = i) ∧ (i ∉ A → ∀ j ∈ R, f j i = x j a) := by
    by_cases hi : i ∈ A
    · exact ⟨i, fun _ ↦ rfl, fun no ↦ (no hi).elim⟩
    have fresh : ∃ a ∈ A, (∀ j ∈ R, f j i = f j a) ∧ a ∉ bad := by
      by_contra! covered
      have sub : {a ∈ A | ∀ j ∈ R, f j i = f j a} ⊆ bad := fun a h ↦ covered a h.1 h.2
      exact (trunc i hi).not_ge ((Set.ncard_le_ncard sub).trans few)
    obtain ⟨a, ha, same, clean⟩ := fresh
    refine ⟨a, fun yes ↦ (hi yes).elim, fun _ j hj ↦ (same j hj).trans ?_⟩
    by_contra miss
    exact clean (Set.mem_biUnion hj ⟨sub_ne_zero.mpr miss, ha⟩)
  choose π keep correct using select
  let L := Replication.read (ZMod 2) π
  refine ⟨V.map L, (Submodule.finrank_map_le _ _).trans rank, ?_⟩
  intro j hj
  refine ⟨L (x j), Submodule.mem_map_of_mem (mem j hj), le_trans ?_ (close j hj)⟩
  refine Set.ncard_le_ncard ?_
  rintro i ⟨hit, _⟩
  change f j i - x j (π i) ≠ 0 at hit
  by_cases hi : i ∈ A
  · rw [keep i hi] at hit
    exact ⟨hit, hi⟩
  exact (hit (sub_eq_zero.mpr (correct i hi j hj))).elim

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Rows with disjoint errors in a rank approximation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def petals (f : J → Bits I) (R : Set J) (u : Bits I) (p : ℕ) :=
  (∀ j ∈ R, wt (f j - u) = p) ∧
    ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (support (f i - u)) (support (f j - u))

def manyRows (n : ℕ) := 4*n*(n+1) + 2*n + 1

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Reversing one or two pivots in a binary chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def undo (v : J → Bits J) (D R X : Set J) (n : ℕ) :=
  (∃ i ∈ X, ∃ a ∈ R \ D, v i a = 1 ∧
     n < {j ∈ X | v j a = 0}.ncard) ∨
  (∃ i ∈ X, ∃ j ∈ X, ∃ a ∈ R \ D, ∃ b ∈ R \ D,
    v i a = 1 ∧ v i b = 0 ∧ v j a = 0 ∧ v j b = 1 ∧
    n < {l ∈ X | v l a = 1 ∧ v l b = 1}.ncard)

def Between (D R B : Set J) :=
  D ∩ R ⊆ B ∧ B ⊆ D ∪ R ∧ (B \ R).ncard < (D \ R).ncard

structure UndoData (W : Space J) (v : J → Bits J) (D R X : Set J)
    (n : ℕ) (i j : J) (B L : Set J) (v' : J → Bits J) : Prop where
  left : i ∈ X
  right : j ∈ X
  middle : Between D R B
  base : IdentityRows W B v'
  keeps : D \ {i,j} ⊆ B
  sub : L ⊆ X
  retained : L ⊆ D \ {i,j}
  many : n < L.ncard
  common : ∀ l ∈ L, v' l = v l + (v i + v j)
  change : ∀ l ∈ D \ {i,j}, v' l - v l ∈ Submodule.span (ZMod 2) {v i,v j}

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Preparing coordinate errors for an inverse pivot -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

structure Prepared (f : J → Bits I) (R : Set J) (C : Set I)
    (X : Set J) (u : Bits I) (p : ℕ) : Prop where
  errors : petals f X u p
  width : p = 1 ∨ p = 2
  avoid : ∀ i ∈ X, ∀ c ∈ C, f i c = u c
  uniform : p = 1 → ∀ i ∈ X, ∀ j ∈ X, ∀ a ∈ support (f i - u), ∀ b ∈ support (f j - u),
    u a = u b ∧ ∀ l ∈ R, f l a = f l b

def preparedLimit (r c k n : ℕ) := r + 2^k * manyRows (c + 2^(r+1)*n)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # A projection preserving the obstruction after one or two pivots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def clip (C : Set I) : Bits I →ₗ[ZMod 2] Bits I where
  toFun := C.indicator
  map_add' := by intro x y; ext i; by_cases h : i ∈ C <;> simp [h]
  map_smul' := by intro a x; ext i; by_cases h : i ∈ C <;> simp [h]

def foldPair (C : Set I) (a b c : I) : Bits I →ₗ[ZMod 2] Bits I :=
  clip C + ((LinearMap.proj a : Bits I →ₗ[ZMod 2] ZMod 2) +
    LinearMap.proj b).smulRight (Pi.single c 1)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Folding two singleton errors into one protected coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations Function
open scoped Classical

variable {I J : Type} {u x : Bits I} {C : Set I} {a b c : I}

private theorem clip_agree (eq : ∀ i ∈ C, x i = u i) : clip C x = clip C u := by
  change C.indicator x = C.indicator u
  exact Set.indicator_congr eq

private theorem clip_support (C : Set I) (x : Bits I) :
    support (clip C x) ⊆ support x ∩ C := by
  intro i hi
  change C.indicator x i ≠ 0 at hi
  by_cases h : i ∈ C
  · exact ⟨by simpa [h] using hi,h⟩
  exact (hi (Set.indicator_of_notMem h _)).elim

private theorem fold_apply (C : Set I) (a b c : I) (x : Bits I) :
    foldPair C a b c x = clip C x + (x a + x b) • Pi.single c 1 := rfl

/-- A new nonzero bit at the target uses at least one discarded bit. -/
theorem foldCost :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I : Type} [Fintype I] (C : Set I) (a b c : I),
      a ∉ C → b ∉ C → ∀ x, wt (foldPair C a b c x) ≤ wt x := by
  intro I _ C a b c ha hb x
  rw [fold_apply]
  by_cases zero : x a + x b = 0
  · rw [zero,zero_smul,add_zero]
    exact Set.ncard_le_ncard ((clip_support C x).trans Set.inter_subset_left)
  have strict : support x ∩ C ⊂ support x := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ?_⟩
    have za : x a = 0 := by_contra fun ne ↦ ha (sub ne).2
    have zb : x b = 0 := by_contra fun ne ↦ hb (sub ne).2
    exact zero (by rw [za,zb,add_zero])
  have sub : support (clip C x + (x a + x b) • Pi.single c 1) ⊆
      insert c (support x ∩ C) := by
    intro i hi
    by_cases hit : i = c
    · exact Or.inl hit
    exact Or.inr (clip_support C x (by simpa [hit] using hi))
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans
    (Set.ncard_lt_ncard strict))

private theorem fold_fixed (C : Set I) (c : I) (eq : x a = x b) :
    foldPair C a b c x = clip C x := by
  rw [fold_apply,eq,CharTwo.add_self_eq_zero,zero_smul,add_zero]

private theorem single_error [Fintype I] (hc : c ∈ support x) (size : wt x ≤ 1) :
    x = Pi.single c 1 := by
  funext i
  by_cases hit : i = c
  · subst i
    rw [Pi.single_eq_same]
    exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hc
  rw [Pi.single_eq_of_ne hit]
  exact by_contra fun ne ↦ hit (Set.ncard_le_one_iff_subsingleton.mp size ne hc)

private theorem fold_unit (ha : a ∉ C) (hb : b ∉ C) (hc : c ∈ C) :
    foldPair C a b c (Pi.single c 1) = Pi.single c 1 := by
  have ac : a ≠ c := fun eq ↦ ha (eq.symm ▸ hc)
  have bc : b ≠ c := fun eq ↦ hb (eq.symm ▸ hc)
  rw [fold_fixed C c (by simp [ac,bc])]
  change C.indicator (Pi.single c 1 : Bits I) = _
  funext i
  by_cases eq : i = c
  · simp [eq,hc]
  simp [eq]

/-- Select distinct error sites even when the two pivot rows coincide. -/
private theorem choose_partner [Fintype J] {X : Set J} {i j : J}
    (many : 2 ≤ X.ncard) (hj : j ∈ X) : ∃ k ∈ X, i ≠ k ∧ (j = i ∨ j = k) := by
  by_cases eq : i = j
  · by_contra! fail
    have small : X.Subsingleton := by
      have same (k) (hk : k ∈ X) : i = k := by_contra fun ne ↦ (fail k hk ne).1 eq.symm
      exact fun l hl k hk ↦ (same l hl).symm.trans (same k hk)
    have := Set.ncard_le_one_iff_subsingleton.mpr small
    omega
  exact ⟨j,hj,eq,.inr rfl⟩

/-- Clipping suffices unless the candidate disagrees on a protected
coordinate. In that case its entire remaining error is at this coordinate,
and folding the selected rows' errors onto it preserves the old rows. -/
theorem saveWitness :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
      (X : Set J) (u : Bits I) (p : ℕ), Prepared f R C X u p → 2 ≤ X.ncard →
      ∀ i ∈ X, ∀ j ∈ X, ∀ e, wt (e - (u + (f i + f j))) + p ≤ 2 →
      ∃ h : Bits I →ₗ[ZMod 2] Bits I, (∀ x, wt (h x) ≤ wt x) ∧
        (∀ l ∈ R, h (f l) = clip C (f l)) ∧ h (f i) = h e ∧ h (f j) = h e := by
  intro I J _ _ f R C X u p prep many i hi j hj e cost
  have same (l) (hl : l ∈ X) : clip C (f l) = clip C u := clip_agree (prep.avoid l hl)
  by_cases agree : ∀ c ∈ C, e c = u c
  · exact ⟨clip C,fun x ↦ Set.ncard_le_ncard ((clip_support C x).trans Set.inter_subset_left),
      fun _ _ ↦ rfl,(same i hi).trans (clip_agree agree).symm,
      (same j hj).trans (clip_agree agree).symm⟩
  push Not at agree
  obtain ⟨c,hc,ne⟩ := agree
  have hit : c ∈ support (e - (u + (f i + f j))) := by
    simp [prep.avoid i hi c hc,prep.avoid j hj c hc,CharTwo.add_self_eq_zero,sub_ne_zero,ne]
  have pos : 0 < wt (e - (u + (f i + f j))) := (Set.ncard_pos (Set.toFinite _)).mpr ⟨c,hit⟩
  have one : p = 1 := by have := prep.width; omega
  have form : e = Pi.single c 1 + (u + (f i + f j)) :=
    sub_eq_iff_eq_add.mp (single_error hit (by omega))
  obtain ⟨k,hk,diff,jk⟩ := choose_partner (i := i) many hj
  have pick (l) (hl : l ∈ X) : ∃ d ∈ support (f l - u), d ∉ C := by
    obtain ⟨d,hd⟩ := (Set.ncard_pos (support (f l - u)).toFinite).mp
      (show 0 < wt (f l - u) by rw [prep.errors.1 l hl,one]; decide)
    exact ⟨d,hd,fun mem ↦ hd (sub_eq_zero.mpr (prep.avoid l hl d mem))⟩
  obtain ⟨a,ai,ha⟩ := pick i hi
  obtain ⟨b,bk,hb⟩ := pick k hk
  obtain ⟨ab,unif⟩ := prep.uniform one i hi k hk a ai b bk
  have apart := Set.disjoint_left.mp (prep.errors.2 i hi k hk diff)
  have ib : f i b = u b := sub_eq_zero.mp (not_ne_iff.mp (fun h ↦ apart h bk))
  have ka : f k a = u a := sub_eq_zero.mp (not_ne_iff.mp (apart ai))
  have flip : ∀ r s : ZMod 2, r - s ≠ 0 → r + s = 1 := by decide
  let h := foldPair C a b c
  have fi : h (f i) = clip C u + Pi.single c 1 := by
    unfold h
    rw [fold_apply,same i hi,ib,← ab,flip _ _ ai,one_smul]
  have fj : h (f j) = clip C u + Pi.single c 1 := by
    rcases jk with rfl|rfl
    · exact fi
    unfold h
    rw [fold_apply,same j hj,ka,ab,add_comm (u b),flip _ _ bk,one_smul]
  have fe : h e = clip C u + Pi.single c 1 := by
    have dbl (z : Bits I) : z + z = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (z i)
    rw [form,map_add,map_add,map_add,fi,fj,dbl,add_zero,
      show h u = clip C u from fold_fixed _ _ ab,
      show h (Pi.single c 1) = Pi.single c 1 from fold_unit ha hb hc,add_comm]
  exact ⟨h,foldCost _ _ _ _ ha hb,fun l hl ↦ fold_fixed _ _ (unif l hl),
    fi.trans fe.symm,fj.trans fe.symm⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Minimal failures of sparse editing between two coordinate bases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def low (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  ∀ v, IdentityRows W D v → editRows (Y ∘ v) D k

structure Minimal (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ) : Prop where
  start : chart W R
  stop : chart W D
  fail : ¬ low W Y D k
  earlier : ∀ B, Between D R B → low W Y B k

def steps (k : ℕ) := 3*(2^k*4)+3

def pivotBound (k : ℕ) := preparedLimit (rowBound k) (columnBound (rowBound k)) (k+1) (steps k)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Transport from a nearest sparse failure to laminar rows on all bases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def nested (x y : Bits I) :=
  support x ⊆ support y ∨ support y ⊆ support x ∨ Disjoint (support x) (support y)

def laminar (f : J → Bits I) (D : Set J) := ∀ i ∈ D, ∀ j ∈ D, nested (f i) (f j)

def laminarCost (f : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ g : J → Bits I, laminar g D ∧ finrank (ZMod 2) (rows (f - g) D) ≤ k

def forest (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits L) (D : Set J) (k : ℕ) :=
  ∀ v, IdentityRows W D v → laminarCost (H ∘ v) D k

def uniformBound (k : ℕ) := k + pivotBound k + 1

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Pair generation from laminar parity constraints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

/-- The constant equation enforces even total parity. -/
def parity (U : Space I) [Fintype I] :=
  dual (U ⊔ Submodule.span (ZMod 2) {(1 : Bits I)})

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Counting predicted rows and the union of a family of tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem unionBound :
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
      (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b := by
  intro I J _ _ A F b
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i A fresh _ ih =>
    intro small
    have eq : (⋃ a ∈ insert i A, F a) = F i ∪ (⋃ a ∈ A, F a) := by
      ext j
      simp
    rw [eq,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i (Set.mem_insert _ _))
      (ih (fun j hj ↦ small j (Set.mem_insert_of_mem _ hj))))

theorem codeRank :
    ∀ {I : Type} [Fintype I] (k : ℕ) (v : Fin k → Bits I),
      finrank (ZMod 2) (codes v) ≤ k ∧ Fintype.card (codes v) ≤ 2^k := by
  intro I _ k v
  have le : finrank (ZMod 2) (codes v) ≤ k := by
    unfold codes
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine le_trans Set.ncard_image_le ?_
    rw [Set.ncard_univ,Nat.card_fin]
  refine ⟨le,?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) le

theorem costFull :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      cost f D Set.univ k ↔ editRows f D k := by
  intro I J _ _ f D k
  simp only [cost,fits,size,Set.inter_univ,editRows,wt]

theorem fits.restrict (h : fits f D C V) (sub : R ⊆ D) : fits f R C V :=
  fun i hi ↦ h i (sub hi)

theorem cost.restrict (h : cost f D C k) (sub : R ⊆ D) : cost f R C k := by
  obtain ⟨F,dim,fit⟩ := h
  exact ⟨F,dim,fit.restrict sub⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Selecting distinct rows with a common approximant -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Module Function
open scoped Classical

theorem fiber :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (D : Set J) (g : J → I) (m n : ℕ),
      (g '' D).ncard ≤ m → m*n < D.ncard →
      ∃ R ⊆ D, n < R.ncard ∧ ∀ i ∈ R, ∀ j ∈ R, g i = g j := by
  intro I J _ _ D g m n few many
  let F := fun a ↦ {j ∈ D | g j = a}
  by_cases big : ∃ a ∈ g '' D, n < (F a).ncard
  · obtain ⟨a, _, size⟩ := big
    exact ⟨F a, fun _ h ↦ h.1, size, fun _ hi _ hj ↦ hi.2.trans hj.2.symm⟩
  push Not at big
  have cover : D ⊆ ⋃ a ∈ g '' D, F a :=
    fun j hj ↦ Set.mem_biUnion (Set.mem_image_of_mem g hj) ⟨hj, rfl⟩
  exact (many.not_ge ((Set.ncard_le_ncard cover).trans
    ((unionBound _ F n big).trans (Nat.mul_le_mul_right n few)))).elim

/-- Keep one row from each class of identical rows before grouping by
the approximant. Rank bounds the number retained from below. -/
theorem largePetals_of_disjoint (dis : (
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (x : Bits I) (n : ℕ),
      Set.InjOn f D → (∀ i ∈ D, wt (f i - x) ≤ 2) → manyRows n < D.ncard →
      ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p)) :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k n : ℕ),
      editRows f D k → 2^k * manyRows n < finrank (ZMod 2) (rows f D) →
      ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p := by
  rintro I J _ _ f D k n ⟨V, rank, edit⟩ many
  choose rep mem value using fun z : f '' D ↦ (show ∃ j ∈ D, f j = z.val from z.property)
  let L := Set.range rep
  have sub : L ⊆ D := Set.range_subset_iff.mpr mem
  have inj : Set.InjOn f L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
    exact congrArg rep (Subtype.ext ((value x).symm.trans (eq.trans (value y))))
  have full : f '' D ⊆ f '' L := fun _ hx ↦
    ⟨_, Set.mem_range_self (⟨_, hx⟩ : f '' D), value _⟩
  have large : 2^k * manyRows n < L.ncard := by
    unfold rows at many
    exact many.trans_le ((finrank_span_le_ncard _ (Set.toFinite _)).trans
      ((Set.ncard_le_ncard full).trans Set.ncard_image_le))
  choose! g inside small using edit
  have few : (g '' L).ncard ≤ 2^k := by
    have images : g '' L ⊆ (V : Set (Bits I)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact inside i (sub hi)
    apply (Set.ncard_le_ncard images).trans
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
      ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  obtain ⟨S, sl, size, same⟩ := fiber L g _ _ few large
  obtain ⟨i, hi⟩ := (Set.ncard_pos S.toFinite).mp (Nat.zero_lt_of_lt size)
  have near (j) (hj : j ∈ S) : wt (f j - g i) ≤ 2 := by
    rw [same i hi j hj]
    exact small j (sub (sl hj))
  obtain ⟨R, rs, bound, rest⟩ := dis f S (g i) n (inj.mono sl) near size
  exact ⟨R, rs.trans (sl.trans sub), bound, rest⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # A common centre with disjoint nonempty row errors -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations Function
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {D : Set J} {x : Bits I} {n : ℕ}

/-- Discard the unique possible row at the centre. -/
private theorem nonzero_rows (inj : Set.InjOn f D) (x : Bits I) :
    ∃ R ⊆ D, D.ncard ≤ R.ncard + 1 ∧ ∀ i ∈ R, 0 < wt (f i - x) := by
  let Z := {i ∈ D | f i = x}
  have small : Z.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun _ hi _ hj ↦ inj hi.1 hj.1 (hi.2.trans hj.2.symm))
  have count := Set.ncard_sdiff_add_ncard_of_subset (show Z ⊆ D from fun _ h ↦ h.1)
  refine ⟨D \ Z,Set.sdiff_subset,by omega,?_⟩
  intro i hi
  have ne : f i - x ≠ 0 := fun eq ↦ hi.2 ⟨hi.1,sub_eq_zero.mp eq⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨j,hj⟩

/-- Moving a shared nonzero coordinate into the centre leaves distinct
singletons, after at most one further deletion. -/
private theorem absorb (inj : Set.InjOn f D) (small : ∀ i ∈ D, wt (f i - x) ≤ 2)
    (big : n+1 < D.ncard) (a : I) (hit : ∀ i ∈ D, a ∈ support (f i - x)) :
    ∃ R ⊆ D, n < R.ncard ∧ ∃ u, petals f R u 1 := by
  let u : Bits I := x + Pi.single a 1
  obtain ⟨R,sub,count,pos⟩ := nonzero_rows inj u
  have one (i) (hi : i ∈ R) : wt (f i - u) = 1 := by
    have live := hit i (sub hi)
    have bit : f i a - x a = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ live
    have inc : support (f i - u) ⊆ support (f i - x) \ {a} := by
      intro j hj
      have ne : j ≠ a := by
        rintro rfl
        exact hj (by simp [u,← sub_sub,bit])
      exact ⟨by simpa [u,ne] using hj,ne⟩
    have upper := Set.ncard_le_ncard inc
    rw [Set.ncard_sdiff_singleton_of_mem live] at upper
    have lo := pos i hi
    have high := small i (sub hi)
    unfold wt at *
    omega
  refine ⟨R,sub,by omega,u,one,?_⟩
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  intro b bi bj
  have eq : support (f i - u) = support (f j - u) := by
    have singleton (k) (hk : k ∈ R) (mem : b ∈ support (f k - u)) :
        support (f k - u) = {b} := by
      obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp (one k hk)
      rw [hc] at mem
      exact hc.trans (congrArg singleton (Set.mem_singleton_iff.mp mem).symm)
    rw [singleton i hi bi,singleton j hj bj]
  exact ne (inj (sub hi) (sub hj) (sub_left_inj.mp (bits_equal eq)))

theorem disjointErrors_of_fiber (fib : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (D : Set J) (g : J → I) (m n : ℕ),
      (g '' D).ncard ≤ m → m*n < D.ncard →
      ∃ R ⊆ D, n < R.ncard ∧ ∀ i ∈ R, ∀ j ∈ R, g i = g j)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (x : Bits I) (n : ℕ),
      Set.InjOn f D → (∀ i ∈ D, wt (f i - x) ≤ 2) → manyRows n < D.ncard →
      ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p := by
  intro I J _ _ f D x n inj small big
  obtain ⟨T,td,count,pos⟩ := nonzero_rows inj x
  let E (i) := support (f i - x)
  let F := {R | R ⊆ T ∧ ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (E i) (E j)}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,by simp⟩
  obtain ⟨R,⟨rt,apart⟩,maximal⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  by_cases large : 2*n < R.ncard
  · -- Select the more frequent of the two possible nonzero weights.
    let g := fun i ↦ decide (wt (f i - x) = 1)
    have bound : (g '' R).ncard ≤ 2 :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
    obtain ⟨S,sr,many,same⟩ := fib R g 2 n bound large
    obtain ⟨j,hj⟩ := (Set.ncard_pos S.toFinite).mp ((Nat.zero_le _).trans_lt many)
    have cases (i) (hi : i ∈ S) : wt (f i - x) = 1 ∨ wt (f i - x) = 2 := by
      have := pos i (rt (sr hi))
      have := small i (td (rt (sr hi)))
      omega
    refine ⟨S,(sr.trans rt).trans td,many,x,_,cases j hj,?_,
      fun i hi k hk ↦ apart i (sr hi) k (sr hk)⟩
    intro i hi
    have eq : wt (f i - x) = 1 ↔ wt (f j - x) = 1 := by simpa [g] using same i hi j hj
    have := cases i hi
    have := cases j hj
    omega
  -- The union of the maximal family meets every remaining error.
  let A := ⋃ i ∈ R, E i
  have few : A.ncard ≤ 4*n :=
    (unionBound R E 2 (fun i hi ↦ small i (td (rt hi)))).trans (by omega)
  let L := fun a ↦ {i ∈ T | a ∈ E i}
  have cover : T ⊆ ⋃ a ∈ A, L a := by
    intro i hi
    by_contra miss
    have dis (j) (hj : j ∈ R) : Disjoint (E i) (E j) := by
      apply Set.disjoint_left.mpr
      intro a ai aj
      exact miss (Set.mem_iUnion₂.mpr ⟨a,Set.mem_iUnion₂.mpr ⟨j,hj,aj⟩,hi,ai⟩)
    have fresh : i ∉ R := by
      intro hr
      obtain ⟨a,ha⟩ := (Set.ncard_pos (E i).toFinite).mp (pos i hi)
      exact Set.disjoint_left.mp (dis i hr) ha ha
    have bigger : insert i R ∈ F := by
      refine ⟨Set.insert_subset hi rt,?_⟩
      rintro j (rfl|hj) k (rfl|hk) ne
      · exact (ne rfl).elim
      · exact dis _ hk
      · exact (dis _ hj).symm
      exact apart _ hj _ hk ne
    have le := maximal _ bigger
    rw [Set.ncard_insert_of_notMem fresh] at le
    exact (Nat.lt_irrefl _) le
  obtain ⟨a,_,many⟩ : ∃ a ∈ A, n+1 < (L a).ncard := by
    by_contra! all
    have le := ((Set.ncard_le_ncard cover).trans (unionBound A L _ all)).trans
      (Nat.mul_le_mul_right (n+1) few)
    unfold manyRows at big
    omega
  have ld : L a ⊆ D := fun _ hi ↦ td hi.1
  obtain ⟨S,sub,manyS,u,pet⟩ := absorb (inj.mono ld)
    (fun i hi ↦ small i (ld hi)) many a (fun _ hi ↦ hi.2)
  exact ⟨S,sub.trans ld,manyS,u,1,.inl rfl,pet⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Avoiding prescribed coordinates in a family of disjoint errors -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Function Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {X : Set J} {u : Bits I} {p : ℕ}

/-- At most one error per forbidden coordinate has to be discarded. -/
private theorem avoid_set (pet : petals f X u p) (C : Set I) :
    ∃ Y ⊆ X, X.ncard ≤ C.ncard + Y.ncard ∧
      ∀ i ∈ Y, ∀ a ∈ C, f i a = u a := by
  let D := {i ∈ X | ∃ a ∈ C, f i a ≠ u a}
  choose a mem diff using fun i : D ↦ i.property.2
  let pick : D → C := fun i ↦ ⟨a i,mem i⟩
  have inj : Injective pick := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have same : a i = a j := congrArg Subtype.val eq
    have hit : a j ∈ support (f j.val - u) := sub_ne_zero.mpr (diff j)
    exact Set.disjoint_left.mp (pet.2 i i.property.1 j j.property.1 ne)
      (show a i ∈ support (f i.val - u) from sub_ne_zero.mpr (diff i)) (same.symm ▸ hit)
  have small : D.ncard ≤ C.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective pick inj
  have count := Set.ncard_sdiff_add_ncard_of_subset (show D ⊆ X from fun _ h ↦ h.1)
  exact ⟨X \ D,Set.sdiff_subset,by omega,fun _ hi a ha ↦
    by_contra fun ne ↦ hi.2 ⟨hi.1,a,ha,ne⟩⟩

theorem thinPetals :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
      (X : Set J) (u : Bits I) (p n : ℕ), petals f X u p → (p = 1 ∨ p = 2) →
      C.ncard + 2^(R.ncard+1) * n < X.ncard →
      ∃ T ⊆ X, n < T.ncard ∧ Prepared f R C T u p := by
  intro I J _ _ f R C X u p n pet width large
  obtain ⟨Y,sub,count,off⟩ := avoid_set pet C
  have many : 2^(R.ncard+1)*n < Y.ncard := by omega
  have keep (T : Set J) (inc : T ⊆ Y) : petals f T u p :=
    ⟨fun i hi ↦ pet.1 i (sub (inc hi)),fun i hi j hj ↦
      pet.2 i (sub (inc hi)) j (sub (inc hj))⟩
  by_cases one : p = 1
  · -- Encode the centre and the row readings at the unique error position.
    let shape (a : I) : Bits (Option R) := fun i ↦
      match i with
      | none => u a
      | some j => f j.val a
    let g (i : J) := ∑ a ∈ (support (f i - u)).toFinset, shape a
    have value (i) (hi : i ∈ Y) (a) (ha : a ∈ support (f i - u)) : g i = shape a := by
      obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp ((pet.1 i (sub hi)).trans one)
      rw [hc] at ha
      have eq : a = c := ha
      simp [g,hc,eq]
    have few : (g '' Y).ncard ≤ 2^(R.ncard+1) := by
      apply (Set.ncard_le_ncard (Set.subset_univ _)).trans
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,
        Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    obtain ⟨T,inc,big,same⟩ := fiber Y g _ _ few many
    refine ⟨T,inc.trans sub,big,keep T inc,width,fun i hi ↦ off i (inc hi),?_⟩
    intro _ i hi j hj a ha b hb
    have eq := same i hi j hj
    rw [value i (inc hi) a ha,value j (inc hj) b hb] at eq
    exact ⟨congrFun eq none,fun l hl ↦ congrFun eq (some ⟨l,hl⟩)⟩
  have le : n ≤ 2^(R.ncard+1)*n := Nat.le_mul_of_pos_left n (by positivity)
  exact ⟨Y,sub,le.trans_lt many,keep Y Set.Subset.rfl,width,off,fun eq ↦ (one eq).elim⟩

theorem commonError :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (X : Set J)
      (u : Bits I) (p k : ℕ) (V : Space I),
      petals f X u p → (p = 1 ∨ p = 2) → finrank (ZMod 2) V ≤ k →
      fits f X Set.univ V → 2^k*4 < X.ncard → ∃ e ∈ V, wt (e - u) + p ≤ 2 := by
  intro I J _ _ f X u p k V pet width rank fit large
  choose! g mem close using fit
  have few : (g '' X).ncard ≤ 2^k := by
    have inc : g '' X ⊆ (V : Set (Bits I)) := by
      rintro _ ⟨i,hi,rfl⟩
      exact mem i hi
    apply (Set.ncard_le_ncard inc).trans
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  obtain ⟨T,sub,big,same⟩ := fiber X g _ _ few large
  obtain ⟨j,hj⟩ := (Set.ncard_pos T.toFinite).mp (Nat.zero_lt_of_lt big)
  let e := g j
  have near (i) (hi : i ∈ T) : wt (f i - e) ≤ 2 := by
    unfold e
    rw [same j hj i hi]
    simpa [size,wt] using close i (sub hi)
  have small : wt (e - u) ≤ 4 := by
    have bound := size_sub Set.univ (f j - u) (f j - e)
    rw [sub_sub_sub_cancel_left] at bound
    simp only [size,Set.inter_univ] at bound
    change wt (e-u) ≤ wt (f j-u) + wt (f j-e) at bound
    rw [pet.1 j (sub hj)] at bound
    have := near j hj
    omega
  -- Among five disjoint errors, one avoids all positions of the common change.
  have rest : petals f T u p :=
    ⟨fun i hi ↦ pet.1 i (sub hi),fun i hi j hj ↦ pet.2 i (sub hi) j (sub hj)⟩
  obtain ⟨Y,inc,count,off⟩ := avoid_set rest (support (e-u))
  unfold wt at small
  obtain ⟨i,hi⟩ := (Set.ncard_pos Y.toFinite).mp (by omega)
  have dis : Disjoint (support (e-u)) (support (f i-u)) :=
    Set.disjoint_left.mpr fun a ha hit ↦ hit (sub_eq_zero.mpr (off i hi a ha))
  have union : support (e-u) ∪ support (f i-u) ⊆ support (f i-e) := by
    intro a ha zero
    have eq : f i a = e a := sub_eq_zero.mp zero
    have sameAt : a ∈ support (e-u) ↔ a ∈ support (f i-u) := by
      simp only [mem_support,Pi.sub_apply,eq]
    exact Set.disjoint_left.mp dis (ha.elim id sameAt.mpr) (ha.elim sameAt.mp id)
  refine ⟨e,mem j (sub hj),?_⟩
  have bound := (Set.ncard_le_ncard union).trans (near i (inc hi))
  rw [Set.ncard_union_eq dis] at bound
  rw [← pet.1 i (sub (inc hi))]
  exact bound

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Preparing errors away from a fixed submatrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem disjointErrors :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (x : Bits I) (n : ℕ),
      Set.InjOn f D → (∀ i ∈ D, wt (f i - x) ≤ 2) → manyRows n < D.ncard →
      ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p := disjointErrors_of_fiber fiber

theorem largePetals :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k n : ℕ),
      editRows f D k → 2^k * manyRows n < finrank (ZMod 2) (rows f D) →
      ∃ R ⊆ D, n < R.ncard ∧ ∃ u p, (p = 1 ∨ p = 2) ∧ petals f R u p := largePetals_of_disjoint disjointErrors

theorem split_span [Fintype I] [Fintype J] (f : J → Bits I) (D R : Set J) :
    finrank (ZMod 2) (rows f D) ≤ R.ncard + finrank (ZMod 2) (rows f (D \ R)) := by
  have incl : rows f D ≤ rows f R ⊔ rows f (D \ R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ R
    · exact (show rows f R ≤ _ from le_sup_left) (Submodule.subset_span ⟨i,h,rfl⟩)
    exact (show rows f (D \ R) ≤ _ from le_sup_right) (Submodule.subset_span ⟨i,⟨hi,h⟩,rfl⟩)
  have := Submodule.finrank_mono incl
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows f R) (rows f (D \ R))
  have bound : finrank (ZMod 2) (rows f R) ≤ R.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  omega

theorem prepare_of_thin (thin : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
      (X : Set J) (u : Bits I) (p n : ℕ), petals f X u p → (p = 1 ∨ p = 2) →
      C.ncard + 2^(R.ncard+1) * n < X.ncard →
      ∃ T ⊆ X, n < T.ncard ∧ Prepared f R C T u p)) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (D R : Set J) (C : Set I) (r c k n : ℕ),
      R.ncard ≤ r → C.ncard ≤ c → editRows f D k →
      preparedLimit r c k n < finrank (ZMod 2) (rows f D) →
      ∃ X ⊆ D \ R, n < X.ncard ∧ ∃ u p, Prepared f R C X u p := by
  intro I J _ _ f D R C r c k n rr cc edit high
  have large : 2^k * manyRows (c + 2^(r+1)*n) < finrank (ZMod 2) (rows f (D \ R)) := by
    have := split_span f D R
    unfold preparedLimit at high
    omega
  have good := (costFull _ _ _).mp (((costFull f D k).mpr edit).restrict
    (show D \ R ⊆ D from Set.sdiff_subset))
  obtain ⟨X,sub,num,u,p,wide,err⟩ := largePetals _ _ _ _ good large
  obtain ⟨T,ts,card,prep⟩ := thin f R C X u p n err wide (lt_of_le_of_lt (by gcongr) num)
  exact ⟨T,ts.trans sub,card,u,p,prep⟩

theorem prepare :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (D R : Set J) (C : Set I) (r c k n : ℕ),
      R.ncard ≤ r → C.ncard ≤ c → editRows f D k →
      preparedLimit r c k n < finrank (ZMod 2) (rows f D) →
      ∃ X ⊆ D \ R, n < X.ncard ∧ ∃ u p, Prepared f R C X u p := prepare_of_thin thinPetals

theorem shiftCost :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (R : Set J)
      (C : Set I) (V : Space I) (h : Bits I →ₗ[ZMod 2] Bits I),
      (∀ x, wt (h x) ≤ wt x) → (∀ l ∈ R, h (f l) = clip C (f l)) →
      (∀ l ∈ R, h (g l - f l) ∈ V.map h) →
      fits g R Set.univ V → fits f R C (V.map h) := by
  intro I J _ _ f g R C V h low fixes inRange fit l hl
  obtain ⟨x,hx,num⟩ := fit l hl
  rw [size,Set.inter_univ] at num
  refine ⟨h x - h (g l - f l),(V.map h).sub_mem ⟨x,hx,rfl⟩ (inRange l hl),?_⟩
  refine le_trans ?_ ((low _).trans num)
  refine Set.ncard_le_ncard ?_
  rintro i ⟨hit,hi⟩
  intro hz
  have eq : h (f l) i = f l i := by
    rw [fixes l hl]
    exact Set.indicator_of_mem hi _
  rw [map_sub,Pi.sub_apply] at hz
  apply hit
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply,eq,sub_eq_zero.mp hz]
  abel

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Combining the tests for all candidate generator lists -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem rowWitness_of_tests (sep : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (C : Set I) (k : ℕ),
      (∃ R ⊆ D, R.ncard ≤ 2^k+1 ∧ ¬ cost f R C k) ∨
      ∃ F : Set (Bits I), 0 ∈ F ∧ F.ncard ≤ 2^k+1 ∧ covers f D C F)) (basis : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ)
      (F : Set (Bits I)), 0 ∈ F → covers f D Set.univ F → cost f D Set.univ k →
      ∃ v w : Fin k → Bits I, (∀ j, v j ∈ F) ∧ (changes v w).ncard ≤ 6*k ∧
        fits f D Set.univ (codes w))) (local' : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ), ¬ cost f D C k → ∀ r (v : Fin k → Bits I),
      ∃ R ⊆ D, R.ncard ≤ rowTree k r ∧
        ∀ w : Fin k → Bits I, (changes v w).ncard ≤ r → ¬ fits f R C (codes w))) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      ¬ cost f D Set.univ k → ∃ R ⊆ D, R.ncard ≤ rowBound k ∧ ¬ cost f R Set.univ k := by
  intro I J _ _ f D k failed
  rcases sep f D Set.univ k with ⟨R,sub,card,miss⟩ | ⟨F,zero,size,cover⟩
  · exact ⟨R,sub,card.trans (Nat.le_add_right ..),miss⟩
  let L := Fin k → F
  let v : L → Fin k → Bits I := fun t i ↦ (t i).val
  choose R sub num block using fun t : L ↦ local' f D _ k failed (6*k) (v t)
  let W := ⋃ t ∈ (Set.univ : Set L), R t
  have incl : W ⊆ D := Set.iUnion₂_subset fun t _ ↦ sub t
  refine ⟨W,incl,?_,?_⟩
  · have count := unionBound Set.univ R _ (fun t _ ↦ num t)
    have c : (Set.univ : Set L).ncard = F.ncard ^ k := by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
        ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rw [c] at count
    exact count.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size k)).trans
      (Nat.le_add_left ..))
  intro fit
  obtain ⟨t,w,mem,small,valid⟩ := basis f W k F zero (fun i hi ↦ cover i (incl hi)) fit
  let l : L := fun i ↦ ⟨t i,mem i⟩
  exact block l w small (valid.restrict (Set.subset_iUnion₂_of_subset l
    (Set.mem_univ l) Set.Subset.rfl))

theorem smallWitness_of_rows (rows' : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      ¬ cost f D Set.univ k → ∃ R ⊆ D, R.ncard ≤ rowBound k ∧ ¬ cost f R Set.univ k)) (pick : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J),
      ∃ A, truncate f R A ∧ A.ncard ≤ columnBound R.ncard))
    (restore : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (R : Set J) (A : Set I) (k : ℕ),
      truncate f R A → cost f R A k → cost f R Set.univ k)) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      ¬ editRows f D k →
      ∃ R ⊆ D, R.ncard ≤ rowBound k ∧
        ∃ A, A.ncard ≤ columnBound (rowBound k) ∧ ¬ cost f R A k := by
  intro I J _ _ f D k fail
  obtain ⟨R,sub,num,miss⟩ := rows' f D k (mt (costFull f D k).mp fail)
  obtain ⟨A,tr,count⟩ := pick f R
  refine ⟨R,sub,num,A,count.trans ?_,mt (restore f R A k tr) miss⟩
  unfold columnBound
  gcongr

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # A bounded certificate for excessive sparse rank cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem failedRow :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ) (v : Fin k → Bits I), ¬ cost f D C k →
      ∃ j ∈ D, ∃ A ⊆ C, A.ncard ≤ samples k ∧
        ∀ w : Fin k → Bits I, fits f {j} C (codes w) → (A ∩ changes v w).Nonempty := failedRow_of_rank codeRank unionBound

theorem localWitness :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
      (C : Set I) (k : ℕ), ¬ cost f D C k → ∀ r (v : Fin k → Bits I),
      ∃ R ⊆ D, R.ncard ≤ rowTree k r ∧
        ∀ w : Fin k → Bits I, (changes v w).ncard ≤ r → ¬ fits f R C (codes w) := localWitness_of_failure failedRow unionBound

theorem rowWitness :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      ¬ cost f D Set.univ k → ∃ R ⊆ D, R.ncard ≤ rowBound k ∧ ¬ cost f R Set.univ k := rowWitness_of_tests farOrCover coverBasis localWitness

theorem truncateExists :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J),
      ∃ A, truncate f R A ∧ A.ncard ≤ columnBound R.ncard := truncateExists_of_union unionBound

theorem restoreColumns :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (R : Set J) (A : Set I) (k : ℕ),
      truncate f R A → cost f R A k → cost f R Set.univ k := restoreColumns_of_union unionBound

theorem smallWitness :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      ¬ editRows f D k →
      ∃ R ⊆ D, R.ncard ≤ rowBound k ∧
        ∃ A, A.ncard ≤ columnBound (rowBound k) ∧ ¬ cost f R A k :=
  smallWitness_of_rows rowWitness truncateExists restoreColumns

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Finding a one- or two-coordinate reversal -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair
open scoped Classical

/-- Unless one active column already misses many rows, every two active
columns have many common hits. A smallest nonempty column support and a
column separating two of its hits then have incomparable supports. -/
theorem findUndo :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (v : J → Bits J) (D R X : Set J) (n : ℕ),
      X ⊆ D \ R → (∀ i ∈ X, ∃ a ∈ R \ D, v i a ≠ 0) →
      (∀ i ∈ X, ∀ j ∈ X, (∀ a ∈ R \ D, v i a = v j a) → i = j) →
      3*n+3 < X.ncard → undo v D R X n := by
  intro J _ v D R X n _ live distinct large
  let H := fun a ↦ {i ∈ X | v i a = 1}
  let Z := fun a ↦ {i ∈ X | v i a = 0}
  let F := {a ∈ R \ D | (H a).Nonempty}
  have bits : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases single : ∃ a ∈ F, n < (Z a).ncard
  · obtain ⟨a, ⟨ha, i, hi, one⟩, many⟩ := single
    exact Or.inl ⟨i, hi, a, ha, one, many⟩
  push Not at single
  obtain ⟨u, hu⟩ := (Set.ncard_pos X.toFinite).mp (show 0 < X.ncard by omega)
  obtain ⟨c, hc, nonzero⟩ := live u hu
  have start : F.Nonempty := ⟨c, hc, u, hu, bits _ nonzero⟩
  obtain ⟨a, ha, least⟩ := Set.exists_min_image F (fun a ↦ (H a).ncard) F.toFinite start
  have few := single a ha
  have many : 2*n+2 < (H a).ncard := by
    have cover : X ⊆ H a ∪ Z a := by
      intro i hi
      by_cases eq : v i a = 0
      · exact .inr ⟨hi, eq⟩
      exact .inl ⟨hi, bits _ eq⟩
    have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have split : ∃ b ∈ F, ∃ i ∈ H a, v i b = 0 := by
    by_contra! all
    have same : (H a).Subsingleton := by
      intro i hi j hj
      apply distinct i hi.1 j hj.1
      intro b hb
      by_cases used : b ∈ F
      · exact (bits _ (all b used i hi)).trans (bits _ (all b used j hj)).symm
      have zero (k) (hk : k ∈ X) : v k b = 0 :=
        by_contra fun ne ↦ used ⟨hb, k, hk, bits _ ne⟩
      exact (zero i hi.1).trans (zero j hj.1).symm
    have := Set.ncard_le_one_iff_subsingleton.mpr same
    omega
  obtain ⟨b, hb, i, hi, ib⟩ := split
  have other : ∃ j ∈ H b, v j a = 0 := by
    by_contra! all
    have strict : H b ⊂ H a :=
      ⟨fun j hj ↦ ⟨hj.1, bits _ (all j hj)⟩, fun sub ↦ zero_ne_one (ib.symm.trans (sub hi).2)⟩
    exact (Set.ncard_lt_ncard strict).not_ge (least b hb)
  obtain ⟨j, hj, ja⟩ := other
  refine Or.inr ⟨i, hi.1, j, hj.1, a, ha.1, b, hb.1, hi.2, ib, ja, hj.2, ?_⟩
  have cover : H a ⊆ {l ∈ X | v l a = 1 ∧ v l b = 1} ∪ Z b := by
    intro l hl
    by_cases eq : v l b = 0
    · exact .inr ⟨hl.1, eq⟩
    exact .inl ⟨hl.1, hl.2, bits _ eq⟩
  have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have := single b hb
  omega

/-- A chart separates the old unit rows. Their common coordinates in
the two charts all vanish, so the new coordinates alone distinguish them. -/
theorem undo_of_move (move : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
      IdentityRows W D v → X ⊆ D \ R → undo v D R X n →
      ∃ i j B L v', UndoData W v D R X n i j B L v')) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
      IdentityRows W D v → chart W R → X ⊆ D \ R → 3*n+3 < X.ncard →
      ∃ i j B L v', UndoData W v D R X n i j B L v' := by
  intro J _ W v D R X n row basis sub large
  have off (i) (hi : i ∈ X) (a) (ha : a ∈ R) (hd : a ∈ D) : v i a = 0 := by
    have ne : a ≠ i := fun eq ↦ (sub hi).2 (eq ▸ ha)
    exact ((row.2 i (sub hi).1).2 a hd).trans (ite_eq_right ne)
  have atSelf (i) (hi : i ∈ X) : v i i = 1 :=
    ((row.2 i (sub hi).1).2 i (sub hi).1).trans (ite_eq_left rfl)
  apply move W v D R X n row sub
  refine findUndo v D R X n sub ?_ ?_ large
  · intro i hi
    by_contra! zero
    have eq : v i = 0 := by
      apply basis.1 _ (row.2 i (sub hi).1).1
      intro a ha
      by_cases hd : a ∈ D
      · exact off i hi a ha hd
      exact zero a ⟨ha, hd⟩
    exact one_ne_zero ((atSelf i hi).symm.trans (congrFun eq i))
  intro i hi j hj same
  have eq : v i = v j := by
    apply basis.1.agree (row.2 i (sub hi).1).1 (row.2 j (sub hj).1).1
    intro a ha
    by_cases hd : a ∈ D
    · exact (off i hi a ha hd).trans (off j hj a ha hd).symm
    exact same a ⟨ha, hd⟩
  by_contra ne
  have read := congrFun eq i
  rw [atSelf i hi, (row.2 j (sub hj).1).2 i (sub hi).1, ite_eq_right ne] at read
  exact one_ne_zero read

end GroupOptimization.DeltaModularIP.Shared.Interpolation

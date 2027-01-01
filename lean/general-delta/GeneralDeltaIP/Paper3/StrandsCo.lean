import GeneralDeltaIP.Paper3.StrandsDensity

/-!
# A small cocircuit by contracting within a complementary hyperplane
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type}

/-- A cocircuit of the restriction to a flat, specified by its complementary hyperplane. -/
structure Cocut (U : Rank E) (F C : Set E) : Prop where
  sub : C ⊆ F
  flat : Flat U (F \ C)
  rank : rk U (F \ C) + 1 = rk U F

def Heavy (U : Rank E) (F : Set E) (k : ℕ) : Prop :=
  ∀ C, Cocut U F C → rk U F < k * rk U C

def Lightest (U : Rank E) (F C D : Set E) : Prop :=
  Cocut U F C ∧ ∀ B, Cocut U F B → (D ∩ C).ncard ≤ (D ∩ B).ncard

def width (q : ℕ) := (q+2)^2

def CoLayer (q : ℕ) : Prop :=
  ∀ (n a k : ℕ), 1 ≤ n → 2 ≤ k →
    ∀ {E : Type} [Fintype E] (U : Rank E) (F : Set E),
      Avoids n q U.rk → Flat U F → pts U F ≤ a * rk U F →
      0 < rk U F → Heavy U F k →
      ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
        rk U F ≤ k * (1 + 2 ^ (width q*a*k) * rk (center U J) H)

def SmallCocircuit (q : ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Rank E) (F : Set E),
      Avoids n q U.rk → Flat U F → r ≤ rk U F →
      ∃ C, Cocut U F C ∧ k * rk U C ≤ rk U F

def CoStart : Prop :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (F C D : Set E) (k : ℕ),
    Flat U F → Simplifies U D → Lightest U F C D → Heavy U F k →
    let H := F \ C
    (rk U C ≤ (D ∩ C).ncard ∧
      ∃ J ⊆ H, Layer (center U J) H F ∧ rk (center U J) F = rk U C)

def CoPrune (q : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (F H J D : Set E) (k m w : ℕ),
    2 ≤ k → J ⊆ H → Layer (center U J) H F →
    (∀ B, Cocut U H B → w < width q*k * (D ∩ B).ncard) →
    width q*k * (D ∩ (H \ J)).ncard ≤ m * w →
    ∃ A ⊆ H, Layer (center U A) H F ∧ Heavy (center U A) H k ∧
      rk (center U J) H ≤ 2 ^ m * rk (center U A) H

def Tall (q : ℕ) : Prop :=
  ∀ n k a t : ℕ, 1 ≤ n → 2 ≤ k →
    (∀ {E : Type} [Fintype E] (U : Rank E), Avoids n q U.rk →
      ∀ H, pts U H ≤ a * rk U H) →
    ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Rank E) (F : Set E),
      Avoids n q U.rk → Flat U F → Heavy U F k → r ≤ rk U F →
      ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
        (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F

variable {E : Type} [Fintype E] {U : Rank E} {F G C : Set E}

omit [Fintype E] in
theorem Cocut.nonempty (h : Cocut U F C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have rank := h.rank
    rw [Set.sdiff_empty] at rank
    omega
  exact ne

/-- Enlarge a nonspanning set to a hyperplane of the restriction. -/
theorem Flat.cocut_avoiding (flat : Flat U F) (sub : G ⊆ F) (lt : rk U G < rk U F) :
    ∃ C ⊆ F \ G, Cocut U F C := by
  let family := {A : Set E | G ⊆ A ∧ A ⊆ F ∧ rk U A < rk U F}
  obtain ⟨A,⟨ga,af,low⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨G,Set.Subset.rfl,sub,lt⟩
  have closed : Flat U A := by
    have top : rk U (hull U A) < rk U F := by rwa [rank_hull]
    exact (Set.eq_of_subset_of_ncard_le (sub_hull U A)
      (best _ ⟨ga.trans (sub_hull U A),flat.contains_hull af,top⟩)).symm
  obtain ⟨e,he,off⟩ := Set.not_subset.mp (show ¬ F ⊆ A from
    fun le ↦ low.not_ge (Rank.mono U le))
  have full : rk U F ≤ rk U (insert e A) := by
    by_contra! bad
    have le := best _ ⟨ga.trans (Set.subset_insert e A),Set.insert_subset he af,bad⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  have hi := Rank.add U A {e}
  have one := Rank.card U {e}
  rw [Set.ncard_singleton] at one
  rw [Set.union_comm,Set.singleton_union] at hi
  have diff : F \ (F \ A) = A := by
    ext i
    have : i ∈ A → i ∈ F := fun h ↦ af h
    simp only [Set.mem_sdiff]
    tauto
  refine ⟨F \ A,fun i hi ↦ ⟨hi.1,fun gi ↦ hi.2 (ga gi)⟩,Set.sdiff_subset,?_,?_⟩
  · rwa [diff]
  · rw [diff]
    omega

theorem cocut_exists (flat : Flat U F) (pos : 0 < U.rk F) :
    ∃ C, Cocut U F C := by
  obtain ⟨C,_,co⟩ := flat.cocut_avoiding (Set.empty_subset F) (by rwa [rank_empty])
  exact ⟨C,co⟩

/-- Contract to rank two. Each point lifts to a non-spanning set and
can therefore capture at most as many representatives of the minimal
cocircuit as the second cocircuit has. -/
theorem co_width {n q : ℕ} {D B : Set E} (excluded : Avoids n q U.rk)
    (flat : Flat U F) (light : Lightest U F C D) (co : Cocut U (F \ C) B) :
    (D ∩ C).ncard ≤ width q * (D ∩ B).ncard := by
  let K := (F \ C) \ B
  let V := center U K
  have r : U.rk K + 2 = U.rk F := by
    have a := light.1.rank
    have b := co.rank
    unfold K
    omega
  have sub : K ⊆ F := Set.sdiff_subset.trans Set.sdiff_subset
  have rank : V.rk F = 2 := by
    have := center_inside U sub
    unfold V
    omega
  have size : (Points V F).ncard ≤ width q := by
    have le := pts_le_pow V F (excluded.pin K)
    rw [rank] at le
    exact le
  have cover : D ∩ C ⊆ (D ∩ C) ∩ ⋃₀ Points V F := by
    intro e he
    have live : e ∉ hull V ∅ := by
      change e ∉ hull (center U K) ∅
      rw [hull_center,Set.empty_union]
      exact fun hit ↦ (co.flat.contains_hull Set.Subset.rfl hit).1.2 he.2
    exact ⟨he,_,singleton_point (sub_hull V F (light.1.sub he.2)) live,sub_hull V {e} rfl⟩
  have bound (P) (hp : P ∈ Points V F) : ((D ∩ C) ∩ P).ncard ≤ (D ∩ B).ncard := by
    have s : P ⊆ F := hp.2.2.trans (show hull V F = F from Height.pinned_flat flat sub).subset
    have le : U.rk (P ∪ K) < U.rk F := by
      have pin := pin_rank U K P
      rw [show rk (center U K) P = 1 from hp.2.1] at pin
      omega
    obtain ⟨A,away,cut⟩ := flat.cocut_avoiding (Set.union_subset s sub) le
    have inc : D ∩ A ⊆ ((D ∩ C) \ P) ∪ (D ∩ B) := by
      rintro i ⟨hd,ha⟩
      obtain ⟨hf,out⟩ := away ha
      by_cases hc : i ∈ C
      · exact .inl ⟨⟨hd,hc⟩,fun hit ↦ out (.inl hit)⟩
      exact .inr ⟨hd,by by_contra nb; exact out (.inr ⟨⟨hf,hc⟩,nb⟩)⟩
    have a := (light.2 A cut).trans ((Set.ncard_le_ncard inc).trans (Set.ncard_union_le _ _))
    have b := split_size (D ∩ C) P
    omega
  exact (Set.ncard_le_ncard cover).trans ((size_cover _ _ _ bound).trans
    (Nat.mul_le_mul_right _ size))

section
variable {D : Set E}

theorem Cocut.rank_le (h : Cocut U F C) (flat : Flat U F) (rep : Simplifies U D) :
    rk U C ≤ (D ∩ C).ncard := by
  have sub : C ⊆ hull U (D ∩ C) := by
    intro i hi
    have live : i ∉ hull U ∅ := fun loop ↦
      (h.flat.contains_hull (Set.empty_subset _) loop).2 hi
    obtain ⟨e,he,same⟩ := (rep.cover i).resolve_left live
    have eq := same
    have mem := flat.contains_hull (Set.singleton_subset_iff.mpr (h.sub hi))
      (eq.symm.subset (sub_hull U {e} rfl))
    have ec : e ∈ C := by
      by_contra miss
      have inside := h.flat.contains_hull (Set.singleton_subset_iff.mpr ⟨mem,miss⟩)
        (eq.subset (sub_hull U {i} rfl))
      exact inside.2 hi
    exact hull_mono U (Set.singleton_subset_iff.mpr (show e ∈ D ∩ C from ⟨he,ec⟩))
      (eq.subset (sub_hull U {i} rfl))
  exact (Rank.mono U sub).trans ((rank_hull U _).trans_le (Rank.card U _))

theorem coStart : CoStart := by
  intro E _ U F C D k flat rep light _
  have cut := light.1
  refine ⟨cut.rank_le flat rep,?_⟩
  obtain ⟨J,sub,span,dim⟩ := U.basis C (F \ C)
  rw [Set.union_sdiff_cancel cut.sub] at span
  have ind := Rank.add U C J
  have card := Rank.card U J
  have high := Height.pinned_rank U (sub.trans Set.sdiff_subset)
  have low := Height.pinned_rank U sub
  have rank := cut.rank
  refine ⟨J,sub,⟨Height.pinned_flat cut.flat sub, Height.pinned_flat flat
    (sub.trans Set.sdiff_subset), Set.sdiff_subset, by omega, ?_⟩, by omega⟩
  have diff : F \ (F \ C) = C := by
    ext i
    have := @cut.sub i
    simp only [Set.mem_sdiff]
    tauto
  rw [diff]
  have := pin_rank U J C
  omega

end

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3

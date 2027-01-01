import GeneralDeltaIP.AstraRegular.GridCount

/-! # Cocircuit pruning over a finite field -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

/-- A cocircuit of the restriction to a flat, specified by its complementary hyperplane. -/
structure Cocut (U : Space 𝕜 E) (F C : Set E) : Prop where
  sub : C ⊆ F
  flat : Flat U (F \ C)
  rank : rk U (F \ C) + 1 = rk U F

def activeOn (F : Set E) (x : Bits 𝕜 E) := {i ∈ F | x i ≠ 0}

def Heavy (U : Space 𝕜 E) (F : Set E) (k : ℕ) : Prop :=
  ∀ C, Cocut U F C → rk U F < k * rk U C

def Lightest (U : Space 𝕜 E) (F C D : Set E) : Prop :=
  Cocut U F C ∧ ∀ B, Cocut U F B → (D ∩ C).ncard ≤ (D ∩ B).ncard

def CoSupport (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E), Flat U F →
    (0 < rk U F → ∃ C, Cocut U F C) ∧
    (∀ C, Cocut U F C → ∃ x ∈ U, activeOn F x = C) ∧
    (∀ x ∈ U, (activeOn F x).Nonempty → ∃ C ⊆ activeOn F x, Cocut U F C)

def CoHalf (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F C D : Set E), Flat U F →
    Lightest U F C D → ∀ B, Cocut U (F \ C) B → (D ∩ C).ncard ≤ Fintype.card 𝕜 * (D ∩ B).ncard

def CoLayer (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (n a k : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → pts U F ≤ a * rk U F →
      0 < rk U F → Heavy U F k →
      ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
        rk U F ≤ k * (1 + 2 ^ (Fintype.card 𝕜*a*k) * rk (center U J) H)

def SmallCocircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → r ≤ rk U F →
      ∃ C, Cocut U F C ∧ k * rk U C ≤ rk U F

end

section

variable {E : Type}

/-- A minimal dependent set of coordinate forms. -/
structure Circuit (U : Space 𝕜 E) (C : Set E) : Prop where
  dep : rk U C < C.ncard
  minimal : ∀ S, S ⊂ C → rk U S = S.ncard

def CircuitDual (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C : Set E),
    Circuit U C ↔ Cocut (dual U) Set.univ C

def SelectCircuit (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ C : Set E, Circuit U C ∧ e ∉ C ∧ nullity U (insert e C) ≤ 2 ∧
        k * overlap U (insert e C) (insert e C)ᶜ ≤ nullity U Set.univ

def SparseSuffix (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a : ℕ, 4 ≤ n → ∃ k : ℕ, 2 ≤ k ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E), OmitBoth n U →
      4 * (a+1) ≤ nullity U Set.univ → nullity U A ≤ 2 →
      k * overlap U A Aᶜ ≤ nullity U Set.univ →
      ∃ B : Set E, Disjoint A B ∧ a ≤ nullity U B ∧ overlap U A B ≤ 1

/-- Replacing a part by a single marked label, seen from the other part. -/
structure Compresses (U V : Space 𝕜 E) (A B : Set E) (f : E) : Prop where
  mark : f ∈ A
  keep : ∀ X ⊆ B, rk V X = rk U X
  read : ∀ X ⊆ B, ∀ Y ⊆ B, overlap V X (insert f Y) = overlap U X (A ∪ Y)
  off : ∀ C, Circuit V C → f ∉ C → C ⊆ B

def CompressMark (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (A B : Set E),
    OmitBoth n U → A.Nonempty → Disjoint A B → overlap U A B ≤ 1 →
    ∃ V : Space 𝕜 E, ∃ f : E, OmitBoth n V ∧ Compresses U V A B f ∧
      nullity U B ≤ nullity V Set.univ

end

section

def CoStart (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F C D : Set E) (k : ℕ),
    Flat U F → Simplifies U D → Lightest U F C D → Heavy U F k →
    let H := F \ C
    (rk U C ≤ (D ∩ C).ncard ∧
      ∃ J ⊆ H, Layer (center U J) H F ∧ rk (center U J) F = rk U C)

def CoPrune (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F H J D : Set E) (k m w : ℕ),
    2 ≤ k → J ⊆ H → Layer (center U J) H F →
    (∀ B, Cocut U H B → w < Fintype.card 𝕜*k * (D ∩ B).ncard) →
    Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ m * w →
    ∃ A ⊆ H, Layer (center U A) H F ∧ Heavy (center U A) H k ∧
      rk (center U J) H ≤ 2 ^ m * rk (center U A) H

def Tall (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k a t : ℕ, 4 ≤ n → 2 ≤ k →
    (∀ {E : Type} [Fintype E] (U : Space 𝕜 E), OmitBoth n U →
      ∀ H, pts U H ≤ a * rk U H) →
    ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → Heavy U F k → r ≤ rk U F →
      ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
        (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F

end

section

theorem mem_center_iff {E : Type} {U : Space 𝕜 E} {J : Set E} {x : Bits 𝕜 E} :
    x ∈ center U J ↔ x ∈ U ∧ ∀ i ∈ J, x i = 0 :=
  ⟨fun h ↦ ⟨h.1,fun i hi ↦ congrFun (LinearMap.mem_ker.mp h.2) ⟨i,hi⟩⟩,
   fun h ↦ ⟨h.1,LinearMap.mem_ker.mpr (funext fun i ↦ h.2 i i.property)⟩⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F G C : Set E}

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
    fun le ↦ low.not_ge (Linking.mono U le))
  have full : rk U F ≤ rk U (insert e A) := by
    by_contra! bad
    have le := best _ ⟨ga.trans (Set.subset_insert e A),Set.insert_subset he af,bad⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  have hi := Capacity.subadd U A {e}
  have one := Capacity.card U {e}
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

/-- A word separating one point from the hyperplane separates its entire complement. -/
theorem Cocut.word (co : Cocut U F C) (flat : Flat U F) :
    ∃ x ∈ U, activeOn F x = C := by
  obtain ⟨e,he⟩ := co.nonempty
  have out (i : E) (hi : i ∈ C) : i ∉ hull U (F \ C) :=
    fun h ↦ ((show hull U (F \ C) = F \ C from co.flat).subset h).2 hi
  have ne := out e he
  rw [mem_hull] at ne
  push Not at ne
  obtain ⟨x,hx,nz⟩ := ne
  have zero (i : E) (hi : i ∈ F \ C) : x i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩
  refine ⟨x,hx.1,Set.Subset.antisymm ?_ ?_⟩
  · rintro i ⟨hi,live⟩
    by_contra miss
    exact live (zero i ⟨hi,miss⟩)
  intro i hi
  refine ⟨co.sub hi,fun z ↦ nz ?_⟩
  have sub : insert i (F \ C) ⊆ F := Set.insert_subset (co.sub hi) Set.sdiff_subset
  have rank : rk U (insert i (F \ C)) = rk U F := by
    have rise : rk U (insert i (F \ C)) ≠ rk U (F \ C) := out i hi
    have lo := Linking.mono U (Set.subset_insert i (F \ C))
    have up := Linking.mono U sub
    have eq := co.rank
    omega
  have member := (flat.hull_eq_of_rank sub rank).symm.subset (co.sub he)
  apply (mem_hull U _ _).mp member x
  refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change x j.val = 0
  rcases j.property with eq | hj
  · rwa [eq]
  exact zero _ hj

theorem coSupport : CoSupport 𝕜 := by
  intro E _ U F flat
  refine ⟨?_,fun _ co ↦ co.word flat,?_⟩
  · intro pos
    obtain ⟨C,_,co⟩ := flat.cocut_avoiding (Set.empty_subset F) (by rwa [rank_empty])
    exact ⟨C,co⟩
  rintro x hx ⟨i,hi,live⟩
  let G := F \ activeOn F x
  have pin : x ∈ center U G := by
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j.val = 0
    by_contra nz
    exact j.property.2 ⟨j.property.1,nz⟩
  have sub : G ⊆ F := Set.sdiff_subset
  have lt : rk U G < rk U F := by
    refine lt_of_le_of_ne (Linking.mono U sub) ?_
    intro eq
    exact live ((mem_hull U G i).mp ((flat.hull_eq_of_rank sub eq).symm.subset hi) x pin)
  obtain ⟨C,avoids,co⟩ := flat.cocut_avoiding sub lt
  refine ⟨C,?_,co⟩
  intro j hj
  by_contra miss
  exact (avoids hj).2 ⟨(avoids hj).1,miss⟩

end

section

variable {E : Type} {U : Space 𝕜 E} {J B H D : Set E}

theorem center_union (U : Space 𝕜 E) (J B : Set E) :
    center U (J ∪ B) = center (center U J) B := by
  ext x
  simp only [mem_center_iff,Set.forall_mem_union,and_assoc]

variable [Fintype E]

/-- A complementary flat in the contraction contains all previously pinned
labels, so the cocircuit avoids those labels and lifts without modification. -/
theorem Cocut.unpin (h : Cocut (center U J) H B) (sub : J ⊆ H) :
    Cocut U H B ∧ B ⊆ H \ J := by
  have flat := h.flat
  rw [Flat,hull_center] at flat
  have avoid : J ⊆ H \ B := Set.subset_union_right.trans
    ((sub_hull U ((H \ B) ∪ J)).trans flat.subset)
  rw [Set.union_eq_self_of_subset_right avoid] at flat
  refine ⟨⟨h.sub,flat,?_⟩,fun i hi ↦ ⟨h.sub hi,fun hj ↦ (avoid hj).2 hi⟩⟩
  have := Height.pinned_rank U avoid
  have := Height.pinned_rank U sub
  have := h.rank
  omega

namespace Pruning

theorem consume [Fintype 𝕜] {w k m : ℕ} (sub : J ⊆ H) (cut : Cocut (center U J) H B)
    (large : ∀ B, Cocut U H B → w < Fintype.card 𝕜*k * (D ∩ B).ncard)
    (budget : Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ m * w) :
    Fintype.card 𝕜*k * (D ∩ (H \ (J ∪ B))).ncard + w < m * w := by
  obtain ⟨original,rest⟩ := cut.unpin sub
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ (H \ J)) B
  have hit : D ∩ (H \ J) ∩ B = D ∩ B := by
    rw [Set.inter_assoc,Set.inter_eq_right.mpr rest]
  have left : (D ∩ (H \ J)) \ B = D ∩ (H \ (J ∪ B)) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [hit,left] at count
  rw [← count,Nat.mul_add] at budget
  have := large B original
  omega

theorem half {k : ℕ} (hk : 2 ≤ k) (cut : Cocut (center U J) H B)
    (low : k * rk (center U J) B ≤ rk (center U J) H) :
    rk (center U J) H ≤ 2 * rk (center U (J ∪ B)) H := by
  rw [center_union]
  have := Height.pinned_rank (center U J) cut.sub
  have := (Nat.mul_le_mul_right _ hk).trans low
  omega

end Pruning

theorem coPrune [Fintype 𝕜] : CoPrune 𝕜 := by
  intro E _ U F H J D k m w hk sub layer large budget
  induction m generalizing J with
  | zero =>
    refine ⟨J,sub,layer,?_,by simp⟩
    intro B cut
    have := Pruning.consume sub cut large budget
    rw [zero_mul] at this
    exact (Nat.not_lt_zero _ this).elim
  | succ m ih =>
    by_cases heavy : Heavy (center U J) H k
    · refine ⟨J,sub,layer,heavy,?_⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    unfold Heavy at heavy
    push Not at heavy
    obtain ⟨B,cut,low⟩ := heavy
    have next := Pruning.consume sub cut large budget
    rw [Nat.succ_mul m w] at next
    have step := Height.pinned_layer layer cut.sub
    rw [← center_union] at step
    obtain ⟨A,inside,top,heavy,rank⟩ :=
      ih (J ∪ B) (Set.union_subset sub cut.sub) step (by omega)
    refine ⟨A,inside,top,heavy,(Pruning.half hk cut low).trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ rank

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F C D : Set E}

theorem Lightest.le_word (light : Lightest U F C D) (flat : Flat U F)
    {x : Bits 𝕜 E} (hx : x ∈ U) (live : (activeOn F x).Nonempty) :
    (D ∩ C).ncard ≤ (D ∩ activeOn F x).ncard := by
  obtain ⟨A,sub,co⟩ := (coSupport U F flat).2.2 x hx live
  exact (light.2 A co).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ sub))

end

section

theorem coHalf [Fintype 𝕜] : CoHalf 𝕜 := by
  intro E _ U F C D flat light B co
  obtain ⟨x,hx,sx⟩ := light.1.word flat
  obtain ⟨y,hy,sy⟩ := co.word light.1.flat
  let T (c : 𝕜) := {i ∈ D ∩ C | y i = c * x i}
  have all : D ∩ C ⊆ ⋃ c, T c := by
    intro i hi
    exact Set.mem_iUnion.mpr ⟨y i / x i, hi, (div_mul_cancel₀ _ (sx.symm.subset hi.2).2).symm⟩
  have bound (c : 𝕜) : (T c).ncard ≤ (D ∩ B).ncard := by
    have same (i : E) (hi : i ∈ F \ C) : (y - c • x) i = y i := by
      have z : x i = 0 := by
        by_contra nz
        exact hi.2 (sx.subset ⟨hi.1,nz⟩)
      simp [z]
    obtain ⟨e,he⟩ := co.nonempty
    have live := sy.symm.subset he
    have lo := light.le_word flat (U.sub_mem hy (U.smul_mem c hx)) ⟨e,live.1.1,by
      rw [same e live.1]
      exact live.2⟩
    have union : D ∩ activeOn F (y - c • x) ⊆ ((D ∩ C) \ T c) ∪ (D ∩ B) := by
      rintro i ⟨hd,hf,nz⟩
      by_cases mem : i ∈ C
      · exact Or.inl ⟨⟨hd,mem⟩,fun h ↦ nz (sub_eq_zero.mpr h.2)⟩
      rw [same i ⟨hf,mem⟩] at nz
      exact Or.inr ⟨hd,sy.subset ⟨⟨hf,mem⟩,nz⟩⟩
    have up := lo.trans ((Set.ncard_le_ncard union).trans (Set.ncard_union_le _ _))
    have := Set.ncard_sdiff_add_ncard_of_subset (show T c ⊆ D ∩ C from fun _ h ↦ h.1)
    omega
  have aux (s : Finset 𝕜) : (⋃ c ∈ s, T c).ncard ≤ s.card * (D ∩ B).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      have eq : (⋃ j ∈ insert c s, T j) = T c ∪ (⋃ j ∈ s, T j) := by ext; simp
      rw [eq, Finset.card_insert_of_notMem hc, Nat.succ_mul, add_comm]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound c) ih)
  exact (Set.ncard_le_ncard all).trans (by simpa using aux univ)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F C D : Set E}

theorem Cocut.rank_le (h : Cocut U F C) (flat : Flat U F) (rep : Simplifies U D) :
    rk U C ≤ (D ∩ C).ncard := by
  have sub : C ⊆ hull U (D ∩ C) := by
    intro i hi
    have live : ¬ ∀ x ∈ U, x i = 0 := by
      intro zero
      have inside := (mem_hull U (F \ C) i).mpr (fun x hx ↦ zero x hx.1)
      exact (h.flat.contains_hull Set.Subset.rfl inside).2 hi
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
  exact (Linking.mono U sub).trans ((rank_hull U _).trans_le (Capacity.card U _))

theorem coStart : CoStart 𝕜 := by
  intro E _ U F C D k flat rep light _
  have cut := light.1
  refine ⟨cut.rank_le flat rep,?_⟩
  obtain ⟨J,sub,_,span,dim⟩ := rank_extend U C (F \ C)
  rw [Set.union_sdiff_cancel cut.sub] at span
  have ind := Capacity.subadd U C J
  have card := Capacity.card U J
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
  have := Outside.pin_rank U J C
  omega

end

section

private theorem append_top {E : Type} {U : Space 𝕜 E} {G : ℕ → Set E} {t b : ℕ}
    {F : Set E} (lad : Ladder U G t) (low : b ≤ rk U (G 0)) (top : Layer U (G t) F) :
    ∃ G' : ℕ → Set E, Ladder U G' (t+1) ∧ b ≤ rk U (G' 0) ∧ G' (t+1) = F := by
  let G' (i : ℕ) := if i ≤ t then G i else F
  have eq (i : ℕ) (hi : i ≤ t) : G' i = G i := ite_eq_left hi
  have last : G' (t+1) = F := ite_eq_right (by omega)
  refine ⟨G',⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact top
  · rw [eq 0 (Nat.zero_le _)]
    exact low

theorem tall_of_layer [Fintype 𝕜] (h : CoLayer 𝕜) : Tall 𝕜 := by
  intro n k a t hn hk sparse
  induction t with
  | zero =>
    refine ⟨(n+1)^2,?_⟩
    intro E _ U F _ flat _ rank
    refine ⟨∅,Set.empty_subset _,fun _ ↦ F,?_⟩
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    rw [eq]
    exact ⟨⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,rank,rfl⟩
  | succ t ih =>
    obtain ⟨r,ih⟩ := ih
    refine ⟨k * (1 + 2 ^ (Fintype.card 𝕜*a*k) * r) + 1,?_⟩
    intro E _ U F omitBoth flat heavy rank
    obtain ⟨J,H,sub,step,next,estimate⟩ := h n a k hn hk U F omitBoth flat
      (sparse U omitBoth F) (by omega) heavy
    have large : r ≤ rk (center U J) H := by
      by_contra! small
      have le := Nat.mul_le_mul_left k
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (Fintype.card 𝕜*a*k)) small.le) 1)
      exact (Nat.not_succ_le_self _) (rank.trans (estimate.trans le))
    obtain ⟨I,inside,G,lad,low,top⟩ := ih (center U J) H
      (paddedExclusion n U J omitBoth).1 step.low next large
    have eq : center U (J ∪ I) = center (center U J) I := by
      ext x
      simp only [mem_center_iff, Set.mem_union]
      grind
    refine ⟨J ∪ I,(Set.union_subset sub inside).trans step.sub,?_⟩
    rw [eq]
    exact append_top lad low (by rw [top]; exact Height.pinned_layer step inside)

end

section

theorem coLayer [Fintype 𝕜] : CoLayer 𝕜 := by
  intro n a k _ hk E _ U F _ flat dens pos heavy
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨C,hC,minimal⟩ := Set.exists_min_image {C | Cocut U F C}
    (fun C ↦ (D ∩ C).ncard) (Set.toFinite _) ((coSupport U F flat).1 pos)
  have best : Lightest U F C D := ⟨hC,minimal⟩
  let H := F \ C
  obtain ⟨rank,J,sub,layer,base⟩ := coStart U F C D k flat rep best heavy
  have high := heavy C hC
  have large (B) (cut : Cocut U H B) : rk U F < Fintype.card 𝕜 * k * (D ∩ B).ncard := by
    refine high.trans_le ?_
    rw [mul_comm (Fintype.card 𝕜) k,mul_assoc]
    exact Nat.mul_le_mul_left _ (rank.trans (coHalf U F C D flat best B cut))
  have budget : Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ Fintype.card 𝕜*a*k * rk U F := by
    have count := Set.ncard_le_ncard (show D ∩ (H \ J) ⊆ D ∩ F from fun _ h ↦ ⟨h.1,h.2.1.1⟩)
    rw [reps_in_flat rep flat] at count
    refine (Nat.mul_le_mul_left _ (count.trans dens)).trans_eq ?_
    ring
  obtain ⟨A,hA,step,highA,bound⟩ := coPrune U F H J D k _ _ hk sub layer large budget
  refine ⟨A,H,hA,step,highA,high.le.trans (Nat.mul_le_mul_left k ?_)⟩
  rw [← base,layer.rise,add_comm]
  exact Nat.add_le_add le_rfl bound

theorem tall [Fintype 𝕜] : Tall 𝕜 := tall_of_layer coLayer

theorem smallCocircuit [Fintype 𝕜] : SmallCocircuit 𝕜 := by
  intro n k hn hk
  obtain ⟨a,_,bound⟩ := density (𝕜 := 𝕜) n hn
  obtain ⟨r,step⟩ := tall (𝕜 := 𝕜) n k a (Fintype.card 𝕜 ^ ((n+1)^2) + 1) hn hk bound
  refine ⟨r,?_⟩
  intro E _ U F excluded flat big
  by_contra! heavy
  obtain ⟨J,_,G,lad,h,_⟩ := step U F excluded flat heavy big
  exact (Nat.not_succ_le_self _) (layerBound n _ G _ (paddedExclusion n U J excluded).1 lad h)

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

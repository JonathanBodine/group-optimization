module

public import GroupOptimization.Local.Basic

/-!
# Reward at a given transversal number

Alternative scale argument for Lemma 3.2. A restriction excludes a set P of vertices. The hypothesis
`Hard (avoid (minima L F) P) (s - 1)`, for s positive, says that its transversal
number is at least s. We first obtain a restriction minimizing the maximum reward.
Then a minimum transversal in any restriction can be split into disjoint blocks,
each of which gives one copy of this reward.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {L : Finset (Finset V)}
variable {F : Finset V → ℝ} {s : ℕ} {R : ℝ}

/-- The minimal positive members of the original family serve in all restrictions. -/
def minima (L : Finset (Finset V)) (F : Finset V → ℝ) := L.filter (MinimalPositive L F)

omit [DecidableEq V] in
@[simp] theorem mem_minima {X : Finset V} : X ∈ minima L F ↔ MinimalPositive L F X :=
  ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨h.1, h⟩⟩

theorem hard_iff_positive {P : Finset V} {b : ℕ} :
    Hard (avoid (minima L F) P) b ↔
      ∀ Q : Finset V, Q.card ≤ b → ∃ X ∈ avoid L P, 0 < F X ∧ Disjoint X Q := by
  constructor
  · intro hh Q hq
    obtain ⟨X, hx, hd⟩ := hh Q hq
    obtain ⟨hm, hp⟩ := mem_avoid.mp hx
    exact ⟨X, mem_avoid.mpr ⟨(mem_minima.mp hm).1, hp⟩, (mem_minima.mp hm).2.1, hd⟩
  intro hh Q hq
  obtain ⟨X, hx, hf, hd⟩ := hh Q hq
  obtain ⟨hl, hp⟩ := mem_avoid.mp hx
  obtain ⟨Y, hsub, hm⟩ := exists_minimal_positive hl hf
  exact ⟨Y, mem_avoid.mpr ⟨mem_minima.mpr hm, Disjoint.mono_left hsub hp⟩,
    Disjoint.mono_left hsub hd⟩

/-- The least possible maximum over restrictions of transversal number at least s. -/
structure Scale (L : Finset (Finset V)) (F : Finset V → ℝ) (s : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  attained : ∃ P : Finset V, Hard (avoid (minima L F) P) (s - 1) ∧
    ∀ X ∈ avoid L P, F X ≤ R
  lower : ∀ P : Finset V, Hard (avoid (minima L F) P) (s - 1) →
    ∃ X ∈ avoid L P, R ≤ F X

/-- The scale exists whenever the original family has transversal number at least s. -/
theorem exists_scale [Fintype V] (h0 : ∅ ∈ L) (h : Hard (minima L F) (s - 1)) :
    ∃ R : ℝ, Scale L F s R := by
  have hm (P : Finset V) : ∃ X ∈ avoid L P, ∀ Y ∈ avoid L P, F Y ≤ F X :=
    exists_max_image _ _ ⟨∅, mem_avoid.mpr ⟨h0, by simp⟩⟩
  choose X hx hmax using hm
  let C := (univ : Finset (Finset V)).filter fun P ↦ Hard (avoid (minima L F) P) (s - 1)
  have he : ∅ ∈ C := mem_filter.mpr ⟨mem_univ _, by simpa [avoid] using h⟩
  obtain ⟨P, hp, hmin⟩ := C.exists_min_image (fun P ↦ F (X P)) ⟨∅, he⟩
  have hh := (mem_filter.mp hp).2
  obtain ⟨Y, hy, hf, _⟩ := hard_iff_positive.mp hh ∅ (Nat.zero_le _)
  exact ⟨F (X P), hf.trans_le (hmax P Y hy), ⟨P, hh, hmax P⟩,
    fun Q hq ↦ ⟨X Q, hx Q, hmin Q (mem_filter.mpr ⟨mem_univ _, hq⟩)⟩⟩

private theorem minimum_transversal [Fintype V] (hz : F ∅ = 0) (P : Finset V) :
    ∃ J : Finset V,
      (∀ X ∈ avoid L P, Disjoint X J → F X ≤ 0) ∧
      ∀ K : Finset V, K.card < J.card → ∃ X ∈ avoid L P, 0 < F X ∧ Disjoint X K := by
  let C := (univ : Finset (Finset V)).filter fun J ↦ ∀ X ∈ avoid L P, Disjoint X J → F X ≤ 0
  have he : univ ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, fun X _ hd ↦ ?_⟩
    have hem : X = ∅ := eq_empty_of_forall_notMem fun v hv ↦
      disjoint_left.mp hd hv (mem_univ _)
    exact (hem ▸ hz.le : F X ≤ 0)
  obtain ⟨J, hj, hmin⟩ := C.exists_min_image card ⟨univ, he⟩
  refine ⟨J, (mem_filter.mp hj).2, fun K hk ↦ ?_⟩
  by_contra! hn
  exact hk.not_ge (hmin K (mem_filter.mpr ⟨mem_univ _, fun X hx hd ↦
    le_of_not_gt fun hpos ↦ hn X hx hpos hd⟩))

/-- A block of s transversal vertices suffices for one unit of reward, while
all transversal vertices outside that block may be excluded. -/
private theorem Scale.block (hr : Scale L F s R) (hs : 0 < s) {J P I : Finset V}
    (hmin : ∀ K : Finset V, K.card < J.card → ∃ X ∈ avoid L P, 0 < F X ∧ Disjoint X K)
    (hi : I ⊆ J) (hcard : I.card = s) :
    ∃ X ∈ avoid L P, R ≤ F X ∧ Disjoint X (J \ I) := by
  have hh : Hard (avoid (minima L F) (P ∪ (J \ I))) (s - 1) := by
    apply hard_iff_positive.mpr
    intro K hk
    have hlt : (K ∪ (J \ I)).card < J.card := by
      have hsum := card_union_le K (J \ I)
      have := card_le_card hi
      rw [card_sdiff_of_subset hi] at hsum
      omega
    obtain ⟨X, hx, hf, hd⟩ := hmin _ hlt
    obtain ⟨hl, hp⟩ := mem_avoid.mp hx
    obtain ⟨hk', hi'⟩ := disjoint_union_right.mp hd
    exact ⟨X, mem_avoid.mpr ⟨hl, disjoint_union_right.mpr ⟨hp, hi'⟩⟩, hf, hk'⟩
  obtain ⟨X, hx, hf⟩ := hr.lower _ hh
  obtain ⟨hl, hd⟩ := mem_avoid.mp hx
  obtain ⟨hp, hi'⟩ := disjoint_union_right.mp hd
  exact ⟨X, mem_avoid.mpr ⟨hl, hp⟩, hf, hi'⟩

/-- Alternative scale argument for Lemma 3.2. Any restriction with transversal number at least k s
attains reward at least k R. -/
theorem Scale.high [Fintype V] (hr : Scale L F s R) (hL : UnionInterClosed L) (h0 : ∅ ∈ L)
    (hF : RewardSupermodular L F) (hz : F ∅ = 0) (hs : 0 < s) {P : Finset V} {k : ℕ}
    (hh : Hard (avoid (minima L F) P) (k * s - 1)) :
    ∃ X ∈ avoid L P, k * R ≤ F X := by
  obtain ⟨J, hit, hmin⟩ := minimum_transversal (L := L) hz P
  have hcard : k * s ≤ J.card := by
    by_contra! hbad
    obtain ⟨X, hx, hf, hd⟩ := hard_iff_positive.mp hh J (by omega)
    exact hf.not_ge (hit X hx hd)
  suffices aux : ∀ n : ℕ, ∀ B ⊆ J, n * s ≤ B.card →
      ∃ X ∈ avoid L P, n * R ≤ F X ∧ Disjoint X (J \ B) by
    obtain ⟨X, hx, hf, _⟩ := aux k J Subset.rfl hcard
    exact ⟨X, hx, hf⟩
  intro n
  induction n with
  | zero =>
    intro B _ _
    exact ⟨∅, mem_avoid.mpr ⟨h0, by simp⟩, by simp [hz], by simp⟩
  | succ n ih =>
    intro B hb hn
    rw [Nat.succ_mul] at hn
    obtain ⟨I, hi, hsize⟩ := exists_subset_card_eq (show s ≤ B.card by omega)
    obtain ⟨X, hx, hfx, hdx⟩ := hr.block hs hmin (hi.trans hb) hsize
    obtain ⟨Y, hy, hfy, hdy⟩ := ih (B \ I) (sdiff_subset.trans hb)
      (by rw [card_sdiff_of_subset hi]; omega)
    obtain ⟨hxl, hxp⟩ := mem_avoid.mp hx
    obtain ⟨hyl, hyp⟩ := mem_avoid.mp hy
    have hd : Disjoint (X ∩ Y) J := by
      refine disjoint_left.mpr fun v hv hj ↦ ?_
      obtain ⟨hvx, hvy⟩ := mem_inter.mp hv
      have hvi : v ∈ I := by
        by_contra h
        exact disjoint_left.mp hdx hvx (mem_sdiff.mpr ⟨hj, h⟩)
      exact disjoint_left.mp hdy hvy
        (mem_sdiff.mpr ⟨hj, fun h ↦ (mem_sdiff.mp h).2 hvi⟩)
    have hnpos := hit _ (mem_avoid.mpr ⟨hL.inter hxl hyl,
      Disjoint.mono_left inter_subset_left hxp⟩) hd
    refine ⟨X ∪ Y, mem_avoid.mpr ⟨hL.union hxl hyl, disjoint_union_left.mpr ⟨hxp, hyp⟩⟩,
      ?_, disjoint_union_left.mpr ⟨?_, ?_⟩⟩
    · push_cast
      linarith [hF hxl hyl]
    · exact Disjoint.mono_right (sdiff_subset_sdiff (Subset.refl J) hi) hdx
    · exact Disjoint.mono_right (sdiff_subset_sdiff (Subset.refl J) sdiff_subset) hdy

/-- Simultaneous scaling and trimming. In the main application
`b = m - 1 + h(m)` and `a = 2 d m`. -/
theorem Scale.trimmed (hr : Scale L F s R) (hL : UnionInterClosed L) (h0 : ∅ ∈ L)
    (hF : RewardSupermodular L F) (hz : F ∅ = 0) {a b : ℕ} {η : ℝ}
    (hs : b + a ≤ s - 1) (hη : R ≤ ((a : ℝ) + 1) * η) :
    ∃ S : Finset (Finset V), (∀ X ∈ S, MinimalPositive L F X) ∧ Hard S b ∧
      ∀ v : V, F (cover S) - η ≤ F (cover (avoid S {v})) := by
  obtain ⟨P, hp, hmax⟩ := hr.attained
  let A := avoid (minima L F) P
  have hm : ∀ X ∈ A, MinimalPositive L F X :=
    fun X hx ↦ mem_minima.mp (mem_avoid.mp hx).1
  have hc : cover A ∈ avoid L P := mem_avoid.mpr
    ⟨cover_mem hL h0 (fun X hx ↦ (hm X hx).1),
      (disjoint_biUnion_left _ _ _).mpr fun _ hx ↦ (mem_avoid.mp hx).2⟩
  exact trim h0 hz hL hF a hm (fun Q hq ↦ hp Q (hq.trans hs)) ((hmax _ hc).trans hη)

end GroupOptimization.Positive.Local

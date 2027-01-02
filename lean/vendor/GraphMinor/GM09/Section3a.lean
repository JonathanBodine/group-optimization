-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section2a
import GraphMinor.GM09.Section2d

/-!
# Graph Minors IX, Section 3 (Part 1): Path Ends, Interval Calculus, (3.1), and (3.4)

This file establishes:
- uniqueness of endpoints of paths (`IsGraphPathWithEnds.ends_eq`) and characterization of
  `pathEnds` and `pathInternalVerts`,
- interval characterizations of `FirstHitIn`, `IsClockwise4`, `Crosses`, and `IsFence`,
- Graph Minors IX, (3.1) (`theorem_3_1`, page 47): any crooked transaction has at most one overpass,
- Graph Minors IX, (3.4) (`theorem_3_4`, page 48): any crooked transaction of cardinality `≥ p`
  (with `p ≥ 2, p ≠ 3`) contains a crooked transaction of cardinality `p`.
-/

public section

namespace GraphMinor.GM09

open Set Graph GraphMinor GraphMinor.Surface

universe u v

variable {α : Type u} {β : Type v}

/-! ## Uniqueness of endpoints of a path -/


/-! ## Interval characterizations of `IsClockwise3`, `FirstHitIn`, `IsClockwise4`, `Crosses`, and `IsFence` -/

namespace CyclicPerm

variable (Ω : CyclicPerm α)

theorem isClockwise3_iff_firstHitIn {v₁ v₂ v₃ : α}
    (hv₁ : v₁ ∈ Ω.bar) (hv₂ : v₂ ∈ Ω.bar) (hv₃ : v₃ ∈ Ω.bar)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    Ω.IsClockwise3 v₁ v₂ v₃ ↔ Ω.FirstHitIn {v₁, v₂, v₃} v₁ v₂ := by
  constructor
  · intro h
    exact (Ω.isClockwise3_iff.mp h).2.2.2.2.2.2.1
  · intro hhit
    rcases Ω.isClockwise3_trichotomy hv₁ hv₂ hv₃ h12 h13 h23 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · have hhit' := (Ω.isClockwise3_iff.mp h).2.2.2.2.2.2.1
      have hset : ({v₁, v₃, v₂} : Set α) = {v₁, v₂, v₃} := by ext x; simp [or_comm]
      rw [hset] at hhit'
      exact (h23 (hhit.unique hhit')).elim

theorem mem_interval_iff_firstHitIn {v₁ v₂ v : α}
    (hv₁ : v₁ ∈ Ω.bar) (hv₂ : v₂ ∈ Ω.bar) (hv : v ∈ Ω.bar)
    (h12 : v₁ ≠ v₂) (hv1 : v ≠ v₁) (hv2 : v ≠ v₂) :
    v ∈ Ω.interval v₁ v₂ ↔ Ω.FirstHitIn {v₁, v, v₂} v₁ v := by
  rw [interval, mem_sep_iff, Ω.isClockwise3_iff_firstHitIn hv₁ hv hv₂ hv1.symm h12 hv2]
  exact ⟨fun h => h.2, fun h => ⟨⟨hv, by simp [hv1, hv2]⟩, h⟩⟩

theorem isClockwise4_iff_interval {v₁ v₂ v₃ v₄ : α} :
    Ω.IsClockwise4 v₁ v₂ v₃ v₄ ↔ v₂ ∈ Ω.interval v₁ v₃ ∧ v₄ ∈ Ω.interval v₃ v₁ := by
  constructor
  · intro h
    obtain ⟨h12, h13, h14, h23, h24, h34, hv₁, hv₂, hv₃, hv₄, hhit0, _, hhit2, _⟩ :=
      Ω.isClockwise4_iff.mp h
    have h2_int : v₂ ∈ Ω.interval v₁ v₃ := by
      rw [Ω.mem_interval_iff_firstHitIn hv₁ hv₃ hv₂ h13 h12.symm h23]
      rcases hhit0 with ⟨k, hk1, rfl, _, hmin⟩
      refine ⟨k, hk1, rfl, by simp, fun j hj1 hjk hj_in => hmin j hj1 hjk ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hj_in ⊢
      rcases hj_in with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have h4_int : v₄ ∈ Ω.interval v₃ v₁ := by
      rw [Ω.mem_interval_iff_firstHitIn hv₃ hv₁ hv₄ h13.symm h34.symm h14.symm]
      rcases hhit2 with ⟨k, hk1, rfl, _, hmin⟩
      refine ⟨k, hk1, rfl, by simp, fun j hj1 hjk hj_in => hmin j hj1 hjk ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hj_in ⊢
      rcases hj_in with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
    exact ⟨h2_int, h4_int⟩
  · rintro ⟨hv₂_int, hv₄_int⟩
    have hv₁ : v₁ ∈ Ω.bar := (Ω.isClockwise3_iff.mp hv₂_int.2).2.2.2.1
    have hv₂ : v₂ ∈ Ω.bar := hv₂_int.1.1
    have hv₃ : v₃ ∈ Ω.bar := (Ω.isClockwise3_iff.mp hv₂_int.2).2.2.2.2.2.1
    have hv₄ : v₄ ∈ Ω.bar := hv₄_int.1.1
    have h12 : v₁ ≠ v₂ := fun h => hv₂_int.1.2 (by simp [h])
    have h13 : v₁ ≠ v₃ := (Ω.isClockwise3_iff.mp hv₂_int.2).2.1
    have h23 : v₂ ≠ v₃ := fun h => hv₂_int.1.2 (by simp [h])
    have h34 : v₃ ≠ v₄ := fun h => hv₄_int.1.2 (by simp [h])
    have h14 : v₁ ≠ v₄ := fun h => hv₄_int.1.2 (by simp [h])
    have h24 : v₂ ≠ v₄ := fun h =>
      disjoint_left.mp (Ω.disjoint_interval_swap v₁ v₃) hv₂_int (h ▸ hv₄_int)
    have hSub : ({v₁, v₂, v₃, v₄} : Set α) ⊆ Ω.bar := by
      rintro x (rfl | rfl | rfl | rfl) <;> assumption
    have hhit_12_3 : Ω.FirstHitIn {v₁, v₂, v₃} v₁ v₂ :=
      (Ω.isClockwise3_iff.mp hv₂_int.2).2.2.2.2.2.2.1
    have hhit_23_1 : Ω.FirstHitIn {v₂, v₃, v₁} v₂ v₃ := by
      have hset : ({v₂, v₃, v₁} : Set α) = {v₁, v₂, v₃} := by ext x; simp [or_comm, or_left_comm]
      rw [hset]
      exact (Ω.isClockwise3_iff.mp hv₂_int.2).2.2.2.2.2.2.2.1
    have hhit_34_1 : Ω.FirstHitIn {v₃, v₄, v₁} v₃ v₄ :=
      (Ω.isClockwise3_iff.mp hv₄_int.2).2.2.2.2.2.2.1
    have hhit_41_3 : Ω.FirstHitIn {v₄, v₁, v₃} v₄ v₁ := by
      have hset : ({v₄, v₁, v₃} : Set α) = {v₃, v₄, v₁} := by ext x; simp [or_comm, or_left_comm]
      rw [hset]
      exact (Ω.isClockwise3_iff.mp hv₄_int.2).2.2.2.2.2.2.2.1
    -- For any `a, b, c` with `FirstHitIn {a, b, c} a b`, the first hit from `a` in `{a, b, c, d}`
    -- cannot be `c`.
    have hnot_third : ∀ {a b c : α} {S : Set α},
        ({a, b, c} : Set α) ⊆ S → b ≠ c →
        Ω.FirstHitIn {a, b, c} a b → ¬ Ω.FirstHitIn S a c := by
      intro a b c S hsub hbc ⟨k₁, hk₁, heq₁, _, hmin₁⟩ ⟨k₂, hk₂, heq₂, _, hmin₂⟩
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact hmin₂ k₁ hk₁ hlt (hsub (by simp [heq₁]))
      · exact hbc (heq₁.symm.trans heq₂)
      · exact hmin₁ k₂ hk₂ hgt (by simp [heq₂])
    have h1_not_3 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₁ v₃ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h23 hhit_12_3
    have h2_not_1 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₂ v₁ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h13.symm hhit_23_1
    have h3_not_1 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₃ v₁ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h14.symm hhit_34_1
    have h4_not_3 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₄ v₃ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h13 hhit_41_3
    -- Also `v₁ ∈ Ω.interval v₄ v₃`, so `FirstHitIn {v₄, v₁, v₃} v₁ v₃`, meaning `v₁` hits `v₃` before `v₄`.
    have hhit_13_4 : Ω.FirstHitIn {v₁, v₃, v₄} v₁ v₃ := by
      have hset : ({v₁, v₃, v₄} : Set α) = {v₃, v₄, v₁} := by ext x; simp [or_comm, or_left_comm]
      rw [hset]
      exact (Ω.isClockwise3_iff.mp hv₄_int.2).2.2.2.2.2.2.2.2
    have h1_not_4 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₁ v₄ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h34 hhit_13_4
    have hhit_31_2 : Ω.FirstHitIn {v₃, v₁, v₂} v₃ v₁ := by
      have hset : ({v₃, v₁, v₂} : Set α) = {v₁, v₂, v₃} := by ext x; simp [or_comm, or_left_comm]
      rw [hset]
      exact (Ω.isClockwise3_iff.mp hv₂_int.2).2.2.2.2.2.2.2.2
    have h3_not_2 : ¬ Ω.FirstHitIn {v₁, v₂, v₃, v₄} v₃ v₂ :=
      hnot_third (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        h12 hhit_31_2
    have hne4 : (Ω.bar ∩ ({v₁, v₂, v₃, v₄} : Set α)).Nonempty := ⟨v₁, hv₁, by simp⟩
    obtain ⟨y₁, hy₁⟩ := Ω.exists_firstHitIn hv₁ hne4
    obtain ⟨y₂, hy₂⟩ := Ω.exists_firstHitIn hv₂ hne4
    obtain ⟨y₃, hy₃⟩ := Ω.exists_firstHitIn hv₃ hne4
    obtain ⟨y₄, hy₄⟩ := Ω.exists_firstHitIn hv₄ hne4
    have hy₁_ne : y₁ ≠ v₁ := fun h => Ω.not_firstHitIn_self hv₁ hv₂ (by simp) h12.symm (h ▸ hy₁)
    have hy₂_ne : y₂ ≠ v₂ := fun h => Ω.not_firstHitIn_self hv₂ hv₃ (by simp) h23.symm (h ▸ hy₂)
    have hy₃_ne : y₃ ≠ v₃ := fun h => Ω.not_firstHitIn_self hv₃ hv₄ (by simp) h34.symm (h ▸ hy₃)
    have hy₄_ne : y₄ ≠ v₄ := fun h => Ω.not_firstHitIn_self hv₄ hv₁ (by simp) h14 (h ▸ hy₄)
    have hy₁_eq : y₁ = v₂ := by
      rcases hy₁.mem_set with rfl | rfl | rfl | rfl
      · exact (hy₁_ne rfl).elim
      · rfl
      · exact (h1_not_3 hy₁).elim
      · exact (h1_not_4 hy₁).elim
    rw [hy₁_eq] at hy₁
    have hy₃_eq : y₃ = v₄ := by
      rcases hy₃.mem_set with rfl | rfl | rfl | rfl
      · exact (h3_not_1 hy₃).elim
      · exact (h3_not_2 hy₃).elim
      · exact (hy₃_ne rfl).elim
      · rfl
    rw [hy₃_eq] at hy₃
    have hy₂_eq : y₂ = v₃ := by
      rcases hy₂.mem_set with rfl | rfl | rfl | rfl
      · exact (h2_not_1 hy₂).elim
      · exact (hy₂_ne rfl).elim
      · rfl
      · exact (h23 (hy₂.inj_left hv₂ hv₃ (by simp) (by simp) hy₃)).elim
    rw [hy₂_eq] at hy₂
    have hy₄_eq : y₄ = v₁ := by
      rcases hy₄.mem_set with rfl | rfl | rfl | rfl
      · rfl
      · exact (h14 (hy₁.inj_left hv₁ hv₄ (by simp) (by simp) hy₄)).elim
      · exact (h4_not_3 hy₄).elim
      · exact (hy₄_ne rfl).elim
    rw [hy₄_eq] at hy₄
    exact Ω.isClockwise4_iff.mpr
      ⟨h12, h13, h14, h23, h24, h34, hv₁, hv₂, hv₃, hv₄, hy₁, hy₂, hy₃, hy₄⟩

theorem crosses_iff_interval {a₁ b₁ a₂ b₂ : α} :
    Ω.Crosses a₁ b₁ a₂ b₂ ↔
      (a₂ ∈ Ω.interval a₁ b₁ ∧ b₂ ∈ Ω.interval b₁ a₁) ∨
        (b₂ ∈ Ω.interval a₁ b₁ ∧ a₂ ∈ Ω.interval b₁ a₁) := by
  change (Ω.IsClockwise4 a₁ a₂ b₁ b₂ ∨ Ω.IsClockwise4 b₂ b₁ a₂ a₁) ↔ _
  have hrot : Ω.IsClockwise4 b₂ b₁ a₂ a₁ ↔ Ω.IsClockwise4 a₁ b₂ b₁ a₂ :=
    ⟨fun h => Ω.isClockwise4_rotate (Ω.isClockwise4_rotate (Ω.isClockwise4_rotate h)),
      fun h => Ω.isClockwise4_rotate h⟩
  rw [hrot, Ω.isClockwise4_iff_interval, Ω.isClockwise4_iff_interval]

theorem Crosses.symm {a₁ b₁ a₂ b₂ : α} (h : Ω.Crosses a₁ b₁ a₂ b₂) :
    Ω.Crosses a₂ b₂ a₁ b₁ := by
  rcases h with h | h
  · exact Or.inr (Ω.isClockwise4_rotate (Ω.isClockwise4_rotate h))
  · exact Or.inl (Ω.isClockwise4_rotate (Ω.isClockwise4_rotate h))

theorem Crosses.swap_left {a₁ b₁ a₂ b₂ : α} (h : Ω.Crosses a₁ b₁ a₂ b₂) :
    Ω.Crosses b₁ a₁ a₂ b₂ := by
  rw [Ω.crosses_iff_interval] at h ⊢
  exact h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)

theorem Crosses.swap_right {a₁ b₁ a₂ b₂ : α} (h : Ω.Crosses a₁ b₁ a₂ b₂) :
    Ω.Crosses a₁ b₁ b₂ a₂ :=
  (h.symm.swap_left).symm

theorem mem_interval_rotate_left {x y z : α} (h : y ∈ Ω.interval x z) :
    z ∈ Ω.interval y x := by
  refine ⟨⟨(Ω.isClockwise3_iff.mp h.2).2.2.2.2.2.1, ?_⟩, Ω.isClockwise3_rotate h.2⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨(Ω.isClockwise3_iff.mp h.2).2.2.1.symm, (Ω.isClockwise3_iff.mp h.2).2.1.symm⟩

theorem mem_interval_rotate_right {x y z : α} (h : y ∈ Ω.interval x z) :
    x ∈ Ω.interval z y :=
  Ω.mem_interval_rotate_left (Ω.mem_interval_rotate_left h)

theorem interval_subset_interval_left {x y z : α} (hy : y ∈ Ω.interval x z) :
    Ω.interval x y ⊆ Ω.interval x z := by
  intro w hw
  have hz_yx : z ∈ Ω.interval y x := Ω.mem_interval_rotate_left hy
  have hcw4 : Ω.IsClockwise4 x w y z := Ω.isClockwise4_iff_interval.mpr ⟨hw, hz_yx⟩
  have hcw4' : Ω.IsClockwise4 w y z x := Ω.isClockwise4_rotate hcw4
  exact Ω.mem_interval_rotate_left (Ω.isClockwise4_iff_interval.mp hcw4').2

theorem interval_subset_interval_right {x y z : α} (hy : y ∈ Ω.interval x z) :
    Ω.interval y z ⊆ Ω.interval x z := by
  intro w hw
  have hx_zy : x ∈ Ω.interval z y := Ω.mem_interval_rotate_right hy
  have hcw4 : Ω.IsClockwise4 y w z x := Ω.isClockwise4_iff_interval.mpr ⟨hw, hx_zy⟩
  have hcw4' : Ω.IsClockwise4 w z x y := Ω.isClockwise4_rotate hcw4
  exact Ω.mem_interval_rotate_right (Ω.isClockwise4_iff_interval.mp hcw4').1

theorem mem_interval_right_of_mem_interval_left {x y z w : α}
    (hy : y ∈ Ω.interval x z) (hw : w ∈ Ω.interval x y) :
    y ∈ Ω.interval w z := by
  have hz_yx : z ∈ Ω.interval y x := Ω.mem_interval_rotate_left hy
  have hcw4 : Ω.IsClockwise4 x w y z := Ω.isClockwise4_iff_interval.mpr ⟨hw, hz_yx⟩
  exact (Ω.isClockwise4_iff_interval.mp (Ω.isClockwise4_rotate hcw4)).1

theorem interval_eq_union_of_mem {x y z : α} (hy : y ∈ Ω.interval x z) :
    Ω.interval x z = Ω.interval x y ∪ {y} ∪ Ω.interval y z := by
  ext w
  simp only [mem_union, mem_singleton_iff]
  constructor
  · intro hw
    by_cases hwy : w = y
    · exact Or.inl (Or.inr hwy)
    · have hx_bar : x ∈ Ω.bar := (Ω.isClockwise3_iff.mp hy.2).2.2.2.1
      have hy_bar : y ∈ Ω.bar := hy.1.1
      have hxy : x ≠ y := fun h => hy.1.2 (by simp [h])
      have hwx : w ≠ x := fun h => hw.1.2 (by simp [h])
      rcases Ω.mem_interval_or_interval_swap hx_bar hy_bar hw.1.1 hxy hwx hwy with hw_xy | hw_yx
      · exact Or.inl (Or.inl hw_xy)
      · exact Or.inr (Ω.mem_interval_right_of_mem_interval_left hw (Ω.mem_interval_rotate_right hw_yx))
  · rintro ((hw | rfl) | hw)
    · exact Ω.interval_subset_interval_left hy hw
    · exact hy
    · exact Ω.interval_subset_interval_right hy hw

end CyclicPerm

/-! ## Proof of (3.1) and (3.4) (pages 47–48) -/


end GraphMinor.GM09

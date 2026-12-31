import GeneralDeltaChallenges.BlockBits
import GeneralDeltaIP.TangleClosure.Cut

/-! # Selecting a maximal free family of order-one blocks

Projection rank is submodular and section rank is supermodular. Each block
outside a maximal free family either adds at most its section rank to the
projection, or adds at least its projection rank to the section. We sum
these inequalities separately to obtain the two sides.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Module Binary
open scoped Classical

variable {ι C : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)

namespace Selection

def proj (D : Set ι) := finrank (ZMod 2) (project U D)
def sect (D : Set ι) := finrank (ZMod 2) (sectionSpace U D)

def r (T : Finset C) := proj U (region p T)
def s (T : Finset C) := sect U (region p T)

omit [Fintype ι] in
theorem single (c : C) : region p {c} = fiber p c := by
  simp [region, fiber]

theorem rank (T : Finset C) : cutOrder U (region p T) + s U p T = r U p T :=
  cutOrder_add_finrank_sectionSpace U _

theorem zero : r U p ∅ = 0 ∧ s U p ∅ = 0 := by
  have h : r U p ∅ = 0 := by
    rw [r, show region p ∅ = ∅ by simp [region]]
    exact Nat.eq_zero_of_le_zero (by simpa [proj] using (project U (∅ : Set ι)).finrank_le)
  exact ⟨h, by have := rank U p ∅; omega⟩

theorem sub_super (A B : Finset C) :
    r U p (A ∪ B) + r U p (A ∩ B) ≤ r U p A + r U p B ∧
    s U p A + s U p B ≤ s U p (A ∪ B) + s U p (A ∩ B) := by
  have hu : region p (A ∪ B) = region p A ∪ region p B := by ext; simp [region]
  have hi : region p (A ∩ B) = region p A ∩ region p B := by ext; simp [region]
  unfold r s
  rw [hu, hi]
  refine ⟨finrank_project_submodular U _ _, ?_⟩
  unfold sect
  have h := finrank_project_submodular U (region p A)ᶜ (region p B)ᶜ
  change proj U _ + proj U _ ≤ proj U _ + proj U _ at h
  rw [← Set.compl_inter, ← Set.compl_union] at h
  unfold proj at h
  have := finrank_sectionSpace_add_finrank_project U (region p A)
  have := finrank_sectionSpace_add_finrank_project U (region p B)
  have := finrank_sectionSpace_add_finrank_project U (region p A ∪ region p B)
  have := finrank_sectionSpace_add_finrank_project U (region p A ∩ region p B)
  omega

theorem insert_rank {c : C} {T : Finset C} (hc : c ∉ T) :
    r U p (insert c T) ≤ r U p {c} + r U p T ∧
    s U p {c} + s U p T ≤ s U p (insert c T) := by
  have h := sub_super U p {c} T
  have hi : ({c} : Finset C) ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_singleton_left.mpr hc)
  rw [singleton_union, hi, (zero U p).1, (zero U p).2, add_zero, add_zero] at h
  exact h

omit [Fintype ι] in
theorem insert_sum {c : C} {T : Finset C} (hc : c ∉ T) :
    projectionRank U p (insert c T) = r U p {c} + projectionRank U p T ∧
    sectionRank U p (insert c T) = s U p {c} + sectionRank U p T := by
  rw [r, s, single]
  simp [projectionRank, sectionRank, sum_insert hc, proj, sect]

end Selection

open Selection

theorem rank_bounds (T : Finset C) :
    finrank (ZMod 2) (project U (region p T)) ≤ projectionRank U p T ∧
    sectionRank U p T ≤ finrank (ZMod 2) (sectionSpace U (region p T)) := by
  change r U p T ≤ _ ∧ _ ≤ s U p T
  induction T using Finset.induction_on with
  | empty => simp [projectionRank, sectionRank, (zero U p).1]
  | @insert c T hc ih =>
    obtain ⟨a,b⟩ := insert_rank U p hc
    obtain ⟨u,v⟩ := insert_sum U p hc
    rw [u, v]
    exact ⟨a.trans (Nat.add_le_add_left ih.1 _), (Nat.add_le_add_left ih.2 _).trans b⟩

theorem freeRanks : FreeRanks := by
  intro ι C _ U p T one free
  have total : T.card + sectionRank U p T = projectionRank U p T := by
    have h := sum_congr (s₁ := T) rfl fun c hc ↦
      (cutOrder_add_finrank_sectionSpace U (fiber p c))
    rw [sum_add_distrib, sum_congr rfl one] at h
    simpa [projectionRank, sectionRank] using h
  have eq := cutOrder_add_finrank_sectionSpace U (region p T)
  rw [show cutOrder U (region p T) = T.card from free] at eq
  obtain ⟨a,b⟩ := rank_bounds U p T
  omega

namespace Selection

/-- A failed extension by one boundary bit forces a loss on at least one side. -/
theorem obstruction {Y : Finset C} {c : C} (one : cutOrder U (fiber p c) = 1)
    (free : Free U p Y) (hc : c ∉ Y) (fail : ¬ Free U p (insert c Y)) :
    r U p (insert c Y) ≤ r U p Y + s U p {c} ∨
    s U p Y + r U p {c} ≤ s U p (insert c Y) := by
  have singleRank := rank U p {c}
  rw [single, one] at singleRank
  have base := rank U p Y
  have extended := rank U p (insert c Y)
  obtain ⟨a,b⟩ := insert_rank U p hc
  unfold Free at free fail
  rw [card_insert_of_notMem hc] at fail
  omega

theorem marginal (Y : Finset C) {c : C} {T : Finset C} (hc : c ∉ T) :
    r U p (Y ∪ insert c T) + r U p Y ≤ r U p (Y ∪ T) + r U p (insert c Y) ∧
    s U p (Y ∪ T) + s U p (insert c Y) ≤ s U p (Y ∪ insert c T) + s U p Y := by
  have h := sub_super U p (Y ∪ T) (insert c Y)
  have hu : (Y ∪ T) ∪ insert c Y = Y ∪ insert c T := by ext; simp
  have hi : (Y ∪ T) ∩ insert c Y = Y := by ext; simp; grind
  rw [hu, hi] at h
  exact h

theorem sum_projection (Y H : Finset C)
    (low : ∀ c ∈ H, r U p (insert c Y) ≤ r U p Y + s U p {c}) :
    r U p (Y ∪ H) ≤ r U p Y + sectionRank U p H := by
  induction H using Finset.induction_on with
  | empty => simp [sectionRank]
  | @insert c H hc ih =>
    have := ih fun j hj ↦ low j (mem_insert_of_mem hj)
    have := low c (mem_insert_self ..)
    have := (marginal U p Y hc).1
    rw [(insert_sum U p hc).2]
    omega

theorem sum_section (Y D : Finset C)
    (high : ∀ c ∈ D, s U p Y + r U p {c} ≤ s U p (insert c Y)) :
    s U p Y + projectionRank U p D ≤ s U p (Y ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp [projectionRank]
  | @insert c D hc ih =>
    have := ih fun j hj ↦ high j (mem_insert_of_mem hj)
    have := high c (mem_insert_self ..)
    have := (marginal U p Y hc).2
    rw [(insert_sum U p hc).1]
    omega

/-- The section on Y survives as independent dimensions beyond H. -/
theorem disjoint_rank {Y H : Finset C} (dis : Disjoint Y H) :
    r U p H + s U p Y ≤ r U p (Y ∪ H) := by
  have hu : region p (Y ∪ H) ∪ (region p Y)ᶜ = Set.univ := by
    ext; simp [region]; tauto
  have hi : region p (Y ∪ H) ∩ (region p Y)ᶜ = region p H := by
    ext i
    have : p i ∈ Y → p i ∈ H → False := fun hy hh ↦ disjoint_left.mp dis hy hh
    simp [region]; tauto
  have h := finrank_project_submodular U (region p (Y ∪ H)) (region p Y)ᶜ
  change proj U _ + proj U _ ≤ r U p (Y ∪ H) + proj U _ at h
  rw [hu, hi] at h
  have eq : proj U Set.univ = finrank (ZMod 2) U := by
    have a := finrank_sectionSpace_add_finrank_project U (region p (∅ : Finset C))
    change s U p ∅ + proj U _ = _ at a
    simpa [region, (zero U p).2] using a
  have eq' : s U p Y + proj U (region p Y)ᶜ = finrank (ZMod 2) U :=
    finrank_sectionSpace_add_finrank_project U _
  rw [eq, ← eq'] at h
  unfold r at h ⊢
  omega

end Selection

theorem select : Select := by
  intro ι C _ U p T one
  let family := T.powerset.filter (Free U p)
  have ne : family.Nonempty := ⟨∅, by simp [family, Free, region]⟩
  obtain ⟨Y,hy,best⟩ := family.exists_max_image card ne
  obtain ⟨ys,free⟩ := mem_filter.mp hy
  have sub : Y ⊆ T := mem_powerset.mp ys
  let low (c : C) := r U p (insert c Y) ≤ r U p Y + s U p {c}
  let H := (T \ Y).filter low
  let D := (T \ Y) \ H
  have dis : Disjoint Y H := by
    exact disjoint_left.mpr fun _ hy hh ↦ (mem_sdiff.mp (mem_filter.mp hh).1).2 hy
  have yd : Disjoint Y D := by
    exact disjoint_left.mpr fun _ hy hd ↦ (mem_sdiff.mp (mem_sdiff.mp hd).1).2 hy
  have hd : Disjoint H D := by
    exact disjoint_left.mpr fun _ hh hd ↦ (mem_sdiff.mp hd).2 hh
  have cover : H ∪ (Y ∪ D) = T := by
    ext c
    have : c ∈ Y → c ∈ T := fun h ↦ sub h
    simp only [D, H, mem_union, mem_sdiff, mem_filter]
    tauto
  refine ⟨Y,H,Y ∪ D,sub,free,disjoint_union_right.mpr ⟨dis.symm,hd⟩,cover,?_⟩
  have base := rank U p Y
  rw [show cutOrder U (region p Y) = Y.card from free] at base
  constructor
  · change r U p H ≤ _
    have := sum_projection U p Y H fun _ hc ↦ (mem_filter.mp hc).2
    have := disjoint_rank U p dis
    omega
  · change _ ≤ s U p (Y ∪ D) + Y.card
    have high (c : C) (hc : c ∈ D) : s U p Y + r U p {c} ≤ s U p (insert c Y) := by
      obtain ⟨out,nh⟩ := mem_sdiff.mp hc
      obtain ⟨ct,cy⟩ := mem_sdiff.mp out
      have fail : ¬ Free U p (insert c Y) := by
        intro more
        have h := best (insert c Y) (mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset ct sub),more⟩)
        rw [card_insert_of_notMem cy] at h
        omega
      exact (obstruction U p (one c ct) free cy fail).resolve_left fun a ↦
        nh (mem_filter.mpr ⟨out,a⟩)
    have eq : r U p Y = projectionRank U p Y :=
      (freeRanks U p Y (fun c hc ↦ one c (sub hc)) free).1
    have add : projectionRank U p (Y ∪ D) = projectionRank U p Y + projectionRank U p D :=
      sum_union yd
    have := sum_section U p Y D high
    omega

end GroupOptimization.GeneralDeltaIP.Block

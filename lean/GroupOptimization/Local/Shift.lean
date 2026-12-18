module

public import GroupOptimization.Local.Pullback

/-!
# Shifting to a high-reward set

After fixing a block of tables at Y, we work on extensions avoiding a few
specified points. The new reward subtracts a total penalty budget, with the
empty value raised to zero. Positive net reward would allow every switch in
the fixed block, so the larger forbidden set can be used in the induction.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] {d : ℕ}
variable {I J : Finset ι} {L : Finset (Finset V)} {F H : Finset V → ℝ}
variable {X Y W Q : Finset V} {a b : ι → G} {u : G} {P : ℝ}

/-- Extensions of Y, expressed as sets of new elements. -/
def additions (L : Finset (Finset V)) (Y Q : Finset V) : Finset (Finset V) :=
  univ.filter fun X ↦ Disjoint X Y ∧ Disjoint X Q ∧ Y ∪ X ∈ L

@[simp] theorem mem_additions :
    X ∈ additions L Y Q ↔ Disjoint X Y ∧ Disjoint X Q ∧ Y ∪ X ∈ L := by
  simp [additions]

theorem empty_additions (hy : Y ∈ L) (Q : Finset V) : ∅ ∈ additions L Y Q := by
  simpa using hy

omit [Fintype V] in
theorem union_pairs (Y X W : Finset V) :
    Y ∪ (X ∩ W) = (Y ∪ X) ∩ (Y ∪ W) ∧ Y ∪ (X ∪ W) = (Y ∪ X) ∪ (Y ∪ W) := by
  constructor <;> ext <;> simp <;> tauto

theorem additions_ring (hL : UnionInterClosed L) (Y Q : Finset V) : UnionInterClosed (additions L Y Q) := by
  constructor
  · intro X W hx hw
    obtain ⟨hxy, hxq, hxl⟩ := mem_additions.mp hx
    obtain ⟨hwy, hwq, hwl⟩ := mem_additions.mp hw
    exact mem_additions.mpr ⟨disjoint_union_left.mpr ⟨hxy, hwy⟩,
      disjoint_union_left.mpr ⟨hxq, hwq⟩, by rw [(union_pairs Y X W).2]; exact hL.union hxl hwl⟩
  intro X W hx hw
  obtain ⟨hxy, hxq, hxl⟩ := mem_additions.mp hx
  obtain ⟨_, _, hwl⟩ := mem_additions.mp hw
  exact mem_additions.mpr ⟨Disjoint.mono_left inter_subset_left hxy,
    Disjoint.mono_left inter_subset_left hxq,
    by rw [(union_pairs Y X W).1]; exact hL.inter hxl hwl⟩

/-- All chains keep their order when passing from extensions to the new elements. -/
theorem additions_pullback
    (hc : ∀ X ∈ additions L Y Q, ∀ W ∈ additions L Y Q,
      slack F (Y ∪ X) (Y ∪ W) ≤ slack H X W) :
    Pullback L (additions L Y Q) F H (Y ∪ ·) := by
  refine ⟨fun _ hx ↦ (mem_additions.mp hx).2.2, fun _ _ _ _ ↦ .inl (union_pairs ..),
    ?_, ?_, fun _ _ hx hw ↦ hc _ hx _ hw⟩
  · intro C ho X W hx hw
    have aux {A B : Finset V} (ha : A ∈ additions L Y Q)
        (hs : (Y ∪ A) ∩ C ⊆ (Y ∪ B) ∩ C) : A ∩ C ⊆ B ∩ C := by
      intro v hv
      obtain ⟨hva, hvc⟩ := mem_inter.mp hv
      have h := hs (mem_inter.mpr ⟨mem_union_right _ hva, hvc⟩)
      exact mem_inter.mpr ⟨(mem_union.mp (mem_inter.mp h).1).resolve_left
        (disjoint_left.mp (mem_additions.mp ha).1 hva), hvc⟩
    exact (ho (mem_additions.mp hx).2.2 (mem_additions.mp hw).2.2).imp (aux hx) (aux hw)
  intro X W _ _ C he
  rw [union_inter_distrib_right, he, ← union_inter_distrib_right]

omit [Fintype V] in
theorem add_slack (F : Finset V → ℝ) (X Y W : Finset V) :
    slack F (Y ∪ X) (Y ∪ W) = slack (fun A ↦ F (Y ∪ A)) X W := by
  unfold slack
  rw [← (union_pairs Y X W).1, ← (union_pairs Y X W).2]

/-- Normalized reward on the extension family. -/
def shift (F : Finset V → ℝ) (Y : Finset V) (P : ℝ) (X : Finset V) : ℝ :=
  if X = ∅ then 0 else F (Y ∪ X) - P

omit [Fintype V] in
theorem shift_slack (hy : F Y ≤ P) (X W : Finset V) :
    slack F (Y ∪ X) (Y ∪ W) ≤ slack (shift F Y P) X W := by
  rw [add_slack]
  by_cases hx : X = ∅
  · simp [hx, slack]
  by_cases hw : W = ∅
  · simp [hw, slack]
  have hle (A : Finset V) : F (Y ∪ A) - P ≤ shift F Y P A := by
    by_cases ha : A = ∅
    · simpa [ha, shift] using hy
    simp [shift, ha]
  have h1 : shift F Y P X = F (Y ∪ X) - P := by simp [shift, hx]
  have h2 : shift F Y P W = F (Y ∪ W) - P := by simp [shift, hw]
  unfold slack
  rw [h1, h2]
  linarith [hle (X ∩ W), hle (X ∪ W)]

namespace Menu

variable [Fintype G] {M : Menu V G ι d} {Z : Finset G}

/-- Transfer the forbidden-label property to the shifted problem. -/
theorem Fixed.shift_safe (hf : M.Fixed J I Y u a b P) (h : M.Valid L J F)
    (hy : Y ∈ L) (hu : u ∈ Z) (hsafe : M.Safe L J F Z)
    (hs : ∀ X ∈ additions L Y Q, ∀ j ∈ I, M.Same j (Y ∪ X) Y) :
    (M.pull (Y ∪ ·) I a u).Safe (additions L Y Q) (J \ I) (shift F Y P)
      (enlarged Z u (fun j ↦ b j - a j) I) := by
  intro X hx c q hc ht
  have hp : Pullback L (additions L Y Q) F (shift F Y P) (Y ∪ ·) :=
    additions_pullback (fun _ _ _ _ ↦ shift_slack (hf.reward_le h hy hsafe hu) _ _)
  by_cases he : X = ∅
  · have hn := (h.pull hp).cost_nonneg hx hc
    simpa [shift, he] using hn
  obtain ⟨w, p, hw, hz, hcost⟩ := hf.lift h hy (hp.maps hx) (hs X hx) hc ht
  rw [show shift F Y P X = F (Y ∪ X) - P by simp [shift, he]]
  linarith [hsafe (Y ∪ X) (hp.maps hx) w p hw hz]

/-- Fix the prescribed patterns with at most d exclusions per fixed table, then
apply the induction bound for the enlarged forbidden set. All further exclusions
can be made outside Y. -/
theorem Fixed.exclude (hf : M.Fixed J I Y u a b P) (h : M.Valid L J F)
    (hL : UnionInterClosed L) (hF : RewardSupermodular L F) (hy : Y ∈ L) (hu : u ∈ Z)
    (hsafe : M.Safe L J F Z)
    (ih : BoundAt V ι d (enlarged Z u (fun j ↦ b j - a j) I)) :
    ∃ Q : Finset V, Q.card ≤ d * I.card +
        bound (Fintype.card G) d (enlarged Z u (fun j ↦ b j - a j) I).card ∧
      Disjoint Y Q ∧ ∀ X ∈ L, Disjoint X Q → F (Y ∪ X) ≤ P := by
  obtain ⟨A, Q, _, hq, hay, hd, hpin⟩ := h.pins hf.sub Y
  have hs : ∀ X ∈ additions L Y Q, ∀ j ∈ I, M.Same j (Y ∪ X) Y := by
    intro X hx
    obtain ⟨_, hdx, hxl⟩ := mem_additions.mp hx
    exact hpin hxl (hay.trans subset_union_left) (disjoint_union_left.mpr ⟨hd, hdx⟩)
  have hle := hf.reward_le h hy hsafe hu
  have hp : Pullback L (additions L Y Q) F (shift F Y P) (Y ∪ ·) :=
    additions_pullback (fun _ _ _ _ ↦ shift_slack hle _ _)
  obtain ⟨R, hr, hit⟩ := ih _ _ _ _ (additions_ring hL Y Q) (empty_additions hy _)
    (hp.supermodular hF) (by simp [shift]) (h.pull hp) (hf.zero (union_empty _))
    (zero_mem_enlarged hu) (hf.shift_safe h hy hu hsafe hs)
  refine ⟨Q ∪ (R \ Y), (card_union_le _ _).trans
    (Nat.add_le_add hq ((card_le_card sdiff_subset).trans hr)),
    disjoint_union_right.mpr ⟨hd, disjoint_sdiff⟩, ?_⟩
  intro X hx hmiss
  obtain ⟨hqx, hrx⟩ := disjoint_union_right.mp hmiss
  have hnew : X \ Y ∈ additions L Y Q := mem_additions.mpr
    ⟨sdiff_disjoint, Disjoint.mono_left sdiff_subset hqx, by
      rw [union_sdiff_self_eq_union]; exact hL.union hy hx⟩
  have hdis : Disjoint (X \ Y) R := by
    refine disjoint_left.mpr fun v hv hvr ↦ ?_
    exact disjoint_left.mp hrx (mem_sdiff.mp hv).1 (mem_sdiff.mpr ⟨hvr, (mem_sdiff.mp hv).2⟩)
  have hl : shift F Y P (X \ Y) ≤ 0 := le_of_not_gt fun hpos ↦
    not_disjoint_iff_nonempty_inter.mpr (hit _ hnew hpos) hdis
  rw [← union_sdiff_self_eq_union]
  by_cases he : X \ Y = ∅
  · simpa [he] using hle
  simpa [shift, he, union_sdiff_self_eq_union] using hl

end Menu

end GroupOptimization.Positive.Local

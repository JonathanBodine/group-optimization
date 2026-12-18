module

public import GroupOptimization.Positive.Basic
public import GroupOptimization.CongruencySubmodular.Data.Families
import Mathlib.Tactic.Linarith

/-!
# Isolating an inclusion-minimal optimum

Paper I, Lemma 2.1. The perturbation of the deletion rewards appears only in this proof.
Its magnitude never needs to be computed by a minimization algorithm. The two transversals
enter the proof of completeness of the list of candidates, not the algorithm.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V G C : Type*} [DecidableEq V] [AddCommGroup G]
variable {L : Finset (Finset V)} {S P Q : Finset V} {g : V → G} {r : G} {h : ℕ}

@[simp]
theorem mem_pin : S ∈ pin L P Q ↔ S ∈ L ∧ P ⊆ S ∧ Disjoint S Q :=
  Finset.mem_filter

theorem pin_ring (hL : UnionInterClosed L) (P Q : Finset V) : UnionInterClosed (pin L P Q) where
  union := by
    intro X Y hX hY
    simp only [mem_pin] at *
    exact ⟨hL.union hX.1 hY.1, hX.2.1.trans Finset.subset_union_left,
      Finset.disjoint_union_left.mpr ⟨hX.2.2, hY.2.2⟩⟩
  inter := by
    intro X Y hX hY
    simp only [mem_pin] at *
    exact ⟨hL.inter hX.1 hY.1, Finset.subset_inter hX.2.1 hY.2.1,
      Disjoint.mono_left Finset.inter_subset_left hX.2.2⟩

theorem SubmodularOn.restrict [Add C] [LE C] {f : Finset V → C} (hf : SubmodularOn L f)
    (P Q : Finset V) : SubmodularOn (pin L P Q) f :=
  fun _ _ hX hY ↦ hf (mem_pin.mp hX).1 (mem_pin.mp hY).1

/-- Ordinary minimization without any tie-breaking requirement. -/
def AttainsMinimum [LE C] (L : Finset (Finset V)) (f : Finset V → C) (S : Finset V) : Prop :=
  S ∈ L ∧ ∀ X ∈ L, f S ≤ f X

/-- An ordinary minimizer contained in every minimizer. -/
def LeastOptimizer [LE C] (L : Finset (Finset V)) (f : Finset V → C) (S : Finset V) : Prop :=
  AttainsMinimum L f S ∧ ∀ X ∈ L, f X ≤ f S → S ⊆ X

/-- An optimum for residue r with no strictly smaller optimum under inclusion. -/
def MinimalOpt [LE C] (L : Finset (Finset V)) (f : Finset V → C) (g : V → G) (r : G)
    (S : Finset V) : Prop :=
  S ∈ L ∧ (∑ v ∈ S, g v) = r ∧
    ∀ X ∈ L, (∑ v ∈ X, g v) = r → f S ≤ f X ∧ (f X ≤ f S → X ⊆ S → S ⊆ X)

section Real

variable {f : Finset V → ℝ}

/-- Nonempty zero-label deletions form a finite collection of strict inequalities. -/
private theorem perturbation (hs : MinimalOpt L f g r S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B ⊆ S, S \ B ∈ L → (∑ v ∈ B, g v) = 0 →
      f S - f (S \ B) + ε * B.card ≤ 0 := by
  classical
  let D := S.powerset.filter fun B ↦
    S \ B ∈ L ∧ (∑ v ∈ B, g v) = 0 ∧ B.Nonempty
  let gap := fun B : Finset V ↦ (f (S \ B) - f S) / B.card
  have pos (B) (hb : B ∈ D) : 0 < gap B := by
    obtain ⟨hbS, hB, hzero, hn⟩ := Finset.mem_filter.mp hb
    have hsub := Finset.mem_powerset.mp hbS
    have hlabel : (∑ v ∈ S \ B, g v) = r := by
      simpa only [hzero, add_zero, hs.2.1] using Finset.sum_sdiff (f := g) hsub
    obtain ⟨hle, ht⟩ := hs.2.2 _ hB hlabel
    have hlt : f S < f (S \ B) := lt_of_le_not_ge hle fun h ↦
      (Finset.sdiff_ssubset hsub hn).2 (ht h Finset.sdiff_subset)
    exact div_pos (sub_pos.mpr hlt) (by exact_mod_cast Finset.card_pos.mpr hn)
  have small : ∃ ε : ℝ, 0 < ε ∧ ∀ B ∈ D, ε ≤ gap B := by
    by_cases hd : D.Nonempty
    · obtain ⟨B, hb, hmin⟩ := D.exists_min_image gap hd
      exact ⟨gap B, pos B hb, hmin⟩
    · exact ⟨1, one_pos, fun B hb ↦ (hd ⟨B, hb⟩).elim⟩
  obtain ⟨ε, he, hε⟩ := small
  refine ⟨ε, he, fun B hb hB hzero ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hn
  · simp
  · have h := hε B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hb, hB, hzero, hn⟩)
    have hc : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hn
    linarith only [(le_div_iff₀ hc).mp h]

private theorem deletions (bound : RewardBound V G h) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (hs : MinimalOpt L f g r S) :
    ∃ P ⊆ S, P.card ≤ h ∧ ∀ X ∈ L, P ⊆ X →
      f S ≤ f (S ∩ X) ∧ (f (S ∩ X) ≤ f S → S ⊆ X) := by
  obtain ⟨ε, he, hε⟩ := perturbation hs
  let A := S.powerset.filter fun B ↦ S \ B ∈ L
  let F := fun B : Finset V ↦ f S - f (S \ B) + ε * B.card
  have mem (B) : B ∈ A ↔ B ⊆ S ∧ S \ B ∈ L := by simp [A]
  have hr : UnionInterClosed A := by
    constructor
    · intro X Y hx hy
      obtain ⟨hsx, hx⟩ := (mem X).mp hx
      obtain ⟨hsy, hy⟩ := (mem Y).mp hy
      rw [mem, Finset.sdiff_union_distrib]
      exact ⟨Finset.union_subset hsx hsy, hL.inter hx hy⟩
    · intro X Y hx hy
      obtain ⟨hsx, hx⟩ := (mem X).mp hx
      obtain ⟨_, hy⟩ := (mem Y).mp hy
      rw [mem, Finset.sdiff_inter_distrib_right]
      exact ⟨Finset.inter_subset_left.trans hsx, hL.union hx hy⟩
  have hsuper : RewardSupermodular A F := by
    intro X Y hx hy
    have hxy := hf ((mem X).mp hx).2 ((mem Y).mp hy).2
    have card : ((X ∪ Y).card : ℝ) + (X ∩ Y).card = (X.card : ℝ) + Y.card := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    unfold F
    rw [Finset.sdiff_inter_distrib_right, Finset.sdiff_union_distrib]
    linarith only [hxy, congrArg (ε * ·) card]
  have hA : ∅ ∈ A := by simp [mem, hs.1]
  obtain ⟨U, hu, hit⟩ := bound A F g hr hA hsuper (by simp [F]) fun X hx ↦
    hε X ((mem X).mp hx).1 ((mem X).mp hx).2
  refine ⟨S ∩ U, Finset.inter_subset_left, (Finset.card_le_card Finset.inter_subset_right).trans hu,
    fun X hx hsub ↦ ?_⟩
  have hy : S \ X ∈ A := (mem _).mpr
    ⟨Finset.sdiff_subset, by rw [Finset.sdiff_sdiff_self_left]; exact hL.inter hs.1 hx⟩
  have hle : F (S \ X) ≤ 0 := by
    by_contra! hpos
    obtain ⟨v, hv⟩ := hit _ hy hpos
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hv
    exact hv.1.2 (hsub (Finset.mem_inter.mpr ⟨hv.1.1, hv.2⟩))
  unfold F at hle
  rw [Finset.sdiff_sdiff_self_left] at hle
  have hc : 0 ≤ ε * (S \ X).card := mul_nonneg he.le (Nat.cast_nonneg _)
  refine ⟨by linarith, fun ht ↦ ?_⟩
  by_contra hn
  have hc' : (0 : ℝ) < (S \ X).card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hn)
  linarith only [ht, hle, mul_pos he hc']

private theorem additions [Fintype V] (bound : RewardBound V G h) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (hs : MinimalOpt L f g r S) :
    ∃ Q : Finset V, Disjoint S Q ∧ Q.card ≤ h ∧ ∀ X ∈ L, Disjoint X Q → f S ≤ f (S ∪ X) := by
  let A := Finset.univ.filter fun B : Finset V ↦ Disjoint S B ∧ S ∪ B ∈ L
  let F := fun B : Finset V ↦ f S - f (S ∪ B)
  have mem (B) : B ∈ A ↔ Disjoint S B ∧ S ∪ B ∈ L := by simp [A]
  have u (X Y : Finset V) : S ∪ (X ∪ Y) = S ∪ X ∪ (S ∪ Y) := by ext; simp; tauto
  have hr : UnionInterClosed A := by
    constructor
    · intro X Y hx hy
      obtain ⟨hsx, hx⟩ := (mem X).mp hx
      obtain ⟨hsy, hy⟩ := (mem Y).mp hy
      rw [mem, u]
      exact ⟨Finset.disjoint_union_right.mpr ⟨hsx, hsy⟩, hL.union hx hy⟩
    · intro X Y hx hy
      obtain ⟨hsx, hx⟩ := (mem X).mp hx
      obtain ⟨_, hy⟩ := (mem Y).mp hy
      rw [mem, Finset.union_inter_distrib_left]
      exact ⟨Disjoint.mono_right Finset.inter_subset_left hsx, hL.inter hx hy⟩
  have hsuper : RewardSupermodular A F := by
    intro X Y hx hy
    have hxy := hf ((mem X).mp hx).2 ((mem Y).mp hy).2
    unfold F
    rw [Finset.union_inter_distrib_left, u]
    linarith only [hxy]
  have hA : ∅ ∈ A := by simp [mem, hs.1]
  obtain ⟨U, hu, hit⟩ := bound A F g hr hA hsuper (by simp [F]) (by
    intro X hx hzero
    obtain ⟨hd, hx⟩ := (mem X).mp hx
    exact sub_nonpos.mpr (hs.2.2 _ hx (by rw [Finset.sum_union hd, hzero, add_zero, hs.2.1])).1)
  refine ⟨U \ S, Finset.sdiff_disjoint.symm, (Finset.card_le_card Finset.sdiff_subset).trans hu,
    fun X hx hd ↦ ?_⟩
  have hU : S ∪ (X \ S) = S ∪ X := by ext; simp
  have hy : X \ S ∈ A := (mem _).mpr
    ⟨Finset.sdiff_disjoint.symm, by rw [hU]; exact hL.union hs.1 hx⟩
  have hle : F (X \ S) ≤ 0 := by
    by_contra! hpos
    obtain ⟨v, hv⟩ := hit _ hy hpos
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hv
    exact Finset.disjoint_left.mp hd hv.1.1 (Finset.mem_sdiff.mpr ⟨hv.2, hv.1.2⟩)
  exact sub_nonpos.mp (by simpa only [F, hU] using hle)

/-- Lemma 2.1 using a transversal bound only on the given ground set. -/
theorem isolation [Fintype V] (bound : RewardBound V G h) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (hs : MinimalOpt L f g r S) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      LeastOptimizer (pin L P Q) f S := by
  obtain ⟨P, hp, hpc, left⟩ := deletions bound hL hf hs
  obtain ⟨Q, hq, hqc, right⟩ := additions bound hL hf hs
  have all (X : Finset V) (hx : X ∈ pin L P Q) : f S ≤ f X ∧ (f X ≤ f S → S ⊆ X) := by
    obtain ⟨hmem, hinc, hexc⟩ := mem_pin.mp hx
    obtain ⟨hl, ht⟩ := left _ hmem hinc
    have hr := right _ hmem hexc
    have hxy := hf hs.1 hmem
    exact ⟨by linarith, fun h ↦ ht (by linarith)⟩
  exact ⟨P, Q, hp, hq, hpc, hqc, ⟨mem_pin.mpr ⟨hs.1, hp, hq⟩, fun X hx ↦ (all X hx).1⟩,
    fun X hx ↦ (all X hx).2⟩

end Real

/-- The same isolation statement at the rational value interface of Theorem 1.1. -/
theorem isolation_rat [Fintype V] {f : Finset V → ℚ} (bound : RewardBound V G h)
    (hL : UnionInterClosed L) (hf : SubmodularOn L f) (hs : MinimalOpt L f g r S) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      LeastOptimizer (pin L P Q) f S := by
  have hf' : SubmodularOn L (fun X ↦ (f X : ℝ)) := by
    intro X Y hx hy
    dsimp only
    exact_mod_cast hf hx hy
  have hs' : MinimalOpt L (fun X ↦ (f X : ℝ)) g r S := by
    simpa only [MinimalOpt, Rat.cast_le] using hs
  simpa only [LeastOptimizer, AttainsMinimum, Rat.cast_le] using isolation bound hL hf' hs'

end GroupOptimization.GroupSFM

module

public import GroupOptimization.Positive.Basic

/-!
# Keeping a hard family of minimal positive sets

After Lemma 3.1, a variant of Lemma 3.2 minimizes the reward of a union
over exclusions of size at most twice the number of nontrivial characters.
The ratio argument in Lemma 3.2 is also used in Appendix C.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]
variable {L R : Finset (Finset V)} {F : Finset V → ℝ} {b : ℕ}

/-- No set of at most b vertices meets the entire family. -/
def Hard (R : Finset (Finset V)) (b : ℕ) : Prop :=
  ∀ P : Finset V, P.card ≤ b → ∃ X ∈ R, Disjoint X P

/-- Members of the family avoiding the prescribed vertices. -/
def avoid (R : Finset (Finset V)) (P : Finset V) : Finset (Finset V) :=
  R.filter fun X ↦ Disjoint X P

@[simp] theorem mem_avoid {X P : Finset V} :
    X ∈ avoid R P ↔ X ∈ R ∧ Disjoint X P := mem_filter

/-- Restoring the excluded vertices turns a transversal of the restriction into
one of the original family. -/
theorem Hard.avoid {c : ℕ} (h : Hard R (b + c)) {P : Finset V} (hp : P.card ≤ c) :
    Hard (Positive.avoid R P) b := by
  intro A ha
  obtain ⟨X, hx, hd⟩ := h (A ∪ P) ((card_union_le _ _).trans (Nat.add_le_add ha hp))
  exact ⟨X, mem_avoid.mpr ⟨hx, (disjoint_union_right.mp hd).2⟩,
    (disjoint_union_right.mp hd).1⟩

/-- A minimal positive member has no proper positive submember of the domain. -/
def MinimalPositive (L : Finset (Finset V)) (F : Finset V → ℝ) (X : Finset V) : Prop :=
  X ∈ L ∧ 0 < F X ∧ ∀ Y ∈ L, Y ⊂ X → F Y ≤ 0

/-- The union of a finite collection of sets, including the empty collection. -/
def cover (R : Finset (Finset V)) : Finset V := R.biUnion id

@[simp] theorem mem_cover {v : V} : v ∈ cover R ↔ ∃ X ∈ R, v ∈ X := by
  simp [cover]

theorem subset_cover {X : Finset V} (h : X ∈ R) : X ⊆ cover R :=
  fun _ hv ↦ mem_cover.mpr ⟨_, h, hv⟩

theorem cover_mem (hL : UnionInterClosed L) (h0 : ∅ ∈ L) (hR : R ⊆ L) : cover R ∈ L := by
  induction R using Finset.induction_on with
  | empty => simpa [cover] using h0
  | @insert X R hx ih =>
    rw [insert_subset_iff] at hR
    simpa only [cover, biUnion_insert, id_eq] using hL.union hR.1 (ih hR.2)

/-- Every positive member contains a minimal positive member. -/
theorem exists_minimal_positive {X : Finset V} (hx : X ∈ L) (hf : 0 < F X) :
    ∃ Y ⊆ X, MinimalPositive L F Y := by
  let A := L.filter fun Y ↦ Y ⊆ X ∧ 0 < F Y
  obtain ⟨Y, hy, hmin⟩ := A.exists_min_image card
    ⟨X, mem_filter.mpr ⟨hx, Subset.rfl, hf⟩⟩
  obtain ⟨hyl, hyx, hfy⟩ := mem_filter.mp hy
  refine ⟨Y, hyx, hyl, hfy, ?_⟩
  intro Z hz hzy
  by_contra! hp
  exact (card_lt_card hzy).not_ge (hmin Z (mem_filter.mpr ⟨hz, hzy.1.trans hyx, hp⟩))

/-- Adjoining any collection of minimal positives cannot decrease the reward. -/
theorem le_union_cover (hL : UnionInterClosed L) (hF : RewardSupermodular L F)
    (hR : ∀ Y ∈ R, MinimalPositive L F Y) {X : Finset V} (hx : X ∈ L) :
    F X ≤ F (X ∪ cover R) := by
  induction R using Finset.induction_on generalizing X with
  | empty => simp [cover]
  | @insert Y R hy ih =>
    obtain ⟨hyl, hfy, hmin⟩ := hR Y (mem_insert_self ..)
    have hstep : F X ≤ F (X ∪ Y) := by
      by_cases h : Y ⊆ X
      · rw [union_eq_left.mpr h]
      have hproper : X ∩ Y ⊂ Y :=
        Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun e ↦
          h (inter_eq_right.mp e)⟩
      linarith [hmin (X ∩ Y) (hL.inter hx hyl) hproper, hF hx hyl]
    rw [show cover (insert Y R) = Y ∪ cover R from biUnion_insert, ← union_assoc]
    exact hstep.trans (ih (fun Z hz ↦ hR Z (mem_insert_of_mem hz)) (hL.union hx hyl))

/-- In particular, the union is optimal within its own down-set in the domain. -/
theorem cover_top (hL : UnionInterClosed L) (hF : RewardSupermodular L F)
    (hR : ∀ Y ∈ R, MinimalPositive L F Y) {X : Finset V}
    (hx : X ∈ L) (hs : X ⊆ cover R) : F X ≤ F (cover R) := by
  simpa only [union_eq_right.mpr hs] using le_union_cover hL hF hR hx

/-- Trimming with an integral budget. Each expensive exclusion strictly lowers the
remaining reward by more than δ. Only the final inequalities are needed later. -/
theorem trim (h0 : ∅ ∈ L) (hz : F ∅ = 0) (hL : UnionInterClosed L) (hF : RewardSupermodular L F) {δ : ℝ} (a : ℕ)
    (hR : ∀ Y ∈ R, MinimalPositive L F Y) (h : Hard R (b + a))
    (hcost : F (cover R) ≤ ((a : ℝ) + 1) * δ) :
    ∃ S : Finset (Finset V), (∀ Y ∈ S, MinimalPositive L F Y) ∧ Hard S b ∧
      ∀ v : V, F (cover S) - δ ≤ F (cover (avoid S {v})) := by
  induction a generalizing R with
  | zero =>
    refine ⟨R, hR, h, fun v ↦ ?_⟩
    have hm : ∀ Y ∈ avoid R {v}, MinimalPositive L F Y :=
      fun Y hy ↦ hR Y (mem_avoid.mp hy).1
    have hn := cover_top hL hF hm h0 (empty_subset _)
    norm_num at hcost
    linarith
  | succ a ih =>
    by_cases good : ∀ v : V, F (cover R) - δ ≤ F (cover (avoid R {v}))
    · exact ⟨R, hR, fun P hp ↦ h P (hp.trans (Nat.le_add_right _ _)), good⟩
    push Not at good
    obtain ⟨v, hv⟩ := good
    have hm : ∀ Y ∈ avoid R {v}, MinimalPositive L F Y :=
      fun Y hy ↦ hR Y (mem_avoid.mp hy).1
    rw [← Nat.add_assoc] at h
    have hc : F (cover (avoid R {v})) ≤ ((a : ℝ) + 1) * δ := by
      push_cast at hcost
      linarith
    exact ih hm (h.avoid (P := {v}) (by simp)) hc

end GroupOptimization.Positive

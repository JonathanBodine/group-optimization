module

public import GroupOptimization.Local.Transversal

/-!
# Optimal choices and the deletion gap

Paper I, Lemma 6.3. Finite lists of options imply finitely many total penalties
at each set. This permits a positive perturbation for deletions from an
inclusion-minimal optimum. The gap is never computed by the algorithm.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [AddCommGroup G] {d : ℕ}
variable {L : Finset (Finset V)} {f : Finset V → ℝ} {M : Menu V G ι d}
variable {S X : Finset V} {J : Finset ι} {r : G} {a : ι → G} {p : ι → ℝ}

/-- The feasible choices and the value comparison, including every penalty. -/
structure Minimum (M : Menu V G ι d) (L : Finset (Finset V)) (J : Finset ι)
    (f : Finset V → ℝ) (r : G) (S : Finset V) (a : ι → G) (p : ι → ℝ) : Prop where
  member : S ∈ L
  choices : M.Choices J S a p
  label : M.value J S a = r
  best : ∀ X ∈ L, ∀ b q, M.Choices J X b q → M.value J X b = r →
    f S + ∑ j ∈ J, p j ≤ f X + ∑ j ∈ J, q j

/-- No proper subset of the minimizing set attains the optimum. -/
structure Minimal (M : Menu V G ι d) (L : Finset (Finset V)) (J : Finset ι)
    (f : Finset V → ℝ) (r : G) (S : Finset V) (a : ι → G) (p : ι → ℝ) : Prop
    extends M.Minimum L J f r S a p where
  least : ∀ X ∈ L, ∀ b q, M.Choices J X b q → M.value J X b = r →
    X ⊆ S → f X + ∑ j ∈ J, q j ≤ f S + ∑ j ∈ J, p j → S ⊆ X

/-- Penalties achievable by a joint choice, ignoring the label. -/
def costs (M : Menu V G ι d) (J : Finset ι) (X : Finset V) : Set ℝ :=
  {t | ∃ b q, M.Choices J X b q ∧ ∑ j ∈ J, q j = t}

omit [AddCommGroup G] in
/-- Finiteness of option lists implies finiteness of joint costs. -/
theorem costs_finite (h : ∀ j ∈ J, {t | ∃ b, M.offer j X b t}.Finite) :
    (M.costs J X).Finite := by
  induction J using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton 0).subset ?_
    rintro z ⟨a, p, _, rfl⟩
    simp
  | @insert j J hj ih =>
    have h₁ := h j (mem_insert_self ..)
    have h₂ := ih (fun i hi ↦ h i (mem_insert_of_mem hi))
    refine (Set.Finite.image2 (· + ·) h₁ h₂).subset ?_
    rintro z ⟨a, p, hp, rfl⟩
    exact ⟨p j, ⟨a j, hp j (mem_insert_self ..)⟩, ∑ i ∈ J, p i,
      ⟨a, p, fun i hi ↦ hp i (mem_insert_of_mem hi), rfl⟩, (sum_insert hj).symm⟩

variable [DecidableEq V]

/-- A single perturbation works for all subsets of S and all choices on them.
Only finiteness of the joint costs at each set is required. -/
theorem Minimal.gap (hs : M.Minimal L J f r S a p)
    (hc : ∀ X ∈ L, (M.costs J X).Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ L, ∀ b q, M.Choices J X b q → M.value J X b = r →
      X ⊆ S → f S + (∑ j ∈ J, p j) + ε * (S \ X).card ≤ f X + ∑ j ∈ J, q j := by
  let gap (X : Finset V) (t : ℝ) := (f X + t - (f S + ∑ j ∈ J, p j)) / (S \ X).card
  let E := ⋃ X ∈ (L : Set (Finset V)), gap X '' M.costs J X
  have hfin : E.Finite := L.finite_toSet.biUnion (fun X hx ↦ (hc X hx).image (gap X))
  let D := E ∩ Set.Ioi 0
  have small : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ D, ε ≤ z := by
    by_cases hn : D.Nonempty
    · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image D id (hfin.inter_of_left _) hn
      exact ⟨z, hz.2, hmin⟩
    exact ⟨1, one_pos, fun z hz ↦ (hn ⟨z, hz⟩).elim⟩
  obtain ⟨ε, hε, hle⟩ := small
  refine ⟨ε, hε, fun X hx b q hq hr hsub ↦ ?_⟩
  have hbest := hs.best X hx b q hq hr
  by_cases he : S ⊆ X
  · simpa [sdiff_eq_empty_iff_subset.mpr he] using hbest
  have hlt := lt_of_le_not_ge hbest (fun h ↦ he (hs.least X hx b q hq hr hsub h))
  have hn : (0 : ℝ) < (S \ X).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr he)
  have hm : (∑ j ∈ J, q j) ∈ M.costs J X := ⟨b, q, hq, rfl⟩
  have hin : gap X (∑ j ∈ J, q j) ∈ D := ⟨Set.mem_iUnion₂.mpr
    ⟨X, hx, Set.mem_image_of_mem _ hm⟩, div_pos (sub_pos.mpr hlt) hn⟩
  have hg := (le_div_iff₀ hn).mp (hle _ hin)
  linarith

end GroupOptimization.Positive.Local.Menu

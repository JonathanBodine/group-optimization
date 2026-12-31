import GeneralDeltaChallenges.RailGridLines
import GeneralDeltaIP.ArcsLevel.Results
import GeneralDeltaIP.ArcsDepth.Results

/-! # Routing the rungs on nested perimeter arcs -/

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Arcs Grid Records SquareTest

variable {n p : ℕ}

private theorem reduceMargin {h d : ℕ} {x : Rim n} (hx : safe h x) (le : d ≤ h) :
    safe d x := by
  unfold safe at *
  omega

private theorem paths (a b : Rung p → Rim n) (dir : Bool)
    (margin : ∀ i, safe (p*3+1) (a i) ∧ safe (p*3+1) (b i))
    (lt : ∀ i, a i < b i)
    (order : ∀ i j, ord i < ord j → Rails.before dir (a i) (a j) ∧ Rails.before dir (b j) (b i)) :
    ∃ w : Rung p → Set (Vertex n),
      (∀ i, NextTo (insert (rimCell (a i)) (w i)) (rimCell (a i)) (rimCell (b i))) ∧
      (∀ i, Disjoint (w i) (Set.range rimCell)) ∧
      ∀ i j, i ≠ j → Disjoint (w i) (w j) := by
  let d := fun i : Rung p ↦ if dir then p*3 - (ord i).val else (ord i).val + 1
  have size (i) : 0 < d i ∧ d i ≤ p*3 := by
    have bound : (ord i).val < p*3 := (ord i).isLt
    unfold d
    split <;> omega
  let w := fun i ↦ inside (a i) (b i) (d i)
  have enclosed (i j) (lo : a i < a j) (hi : b j < b i) (deep : d j < d i) :
      Disjoint (w i) (w j) :=
    nested lo (lt j) hi
      (reduceMargin (margin i).1 (Nat.succ_le_succ (size i).2))
      (reduceMargin (margin i).2 (Nat.succ_le_succ (size i).2))
      (reduceMargin (margin j).1 (Nat.succ_le_succ (size j).2))
      (reduceMargin (margin j).2 (Nat.succ_le_succ (size j).2)) deep
  have apart (i j) (ij : ord i < ord j) : Disjoint (w i) (w j) := by
    obtain ⟨lo,hi⟩ := order i j ij
    have bound : (ord j).val < p*3 := (ord j).isLt
    cases dir
    · exact (enclosed j i lo hi (by simp [d]; omega)).symm
    · exact enclosed i j lo hi (by simp [d]; omega)
  refine ⟨w,?_,?_,?_⟩
  · intro i
    have le := (size i).2.trans (Nat.le_succ _)
    exact turn (lt i) (reduceMargin (margin i).1 le) (reduceMargin (margin i).2 le) (size i).1
  · intro i
    have le := (size i).2.trans (Nat.le_succ _)
    exact off (size i).1 (reduceMargin (margin i).1 le) (reduceMargin (margin i).2 le)
  · intro i j ne
    have diff : ord i ≠ ord j := fun eq ↦ ne (finProdFinEquiv.injective eq)
    exact (lt_or_gt_of_ne diff).elim (apart i j) (fun h ↦ (apart j i h).symm)

theorem rungs : Rungs := by
  intro n p f dir lines
  rcases lines.split with left | right
  · unfold cable
    simp only [min_eq_left (left _ _).le, max_eq_right (left _ _).le]
    apply paths _ _ dir (fun i ↦ ⟨lines.margin _,lines.margin _⟩) (fun i ↦ left i i)
    intro i j ij
    exact ⟨lines.order false i j ij,by
      cases dir <;> exact lines.order true i j ij⟩
  · unfold cable
    simp only [min_eq_right (right _ _).le, max_eq_left (right _ _).le]
    apply paths _ _ (!dir) (fun i ↦ ⟨lines.margin _,lines.margin _⟩) (fun i ↦ right i i)
    intro i j ij
    exact ⟨lines.order true i j ij,by
      cases dir <;> exact lines.order false i j ij⟩

end GroupOptimization.GeneralDeltaIP.RailGrid

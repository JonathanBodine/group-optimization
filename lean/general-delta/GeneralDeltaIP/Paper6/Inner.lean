import GeneralDeltaIP.Paper6.Axis

/-! # Finding an orthant-compatible nonzero direction

If a pivot ray disagrees with the current signs, move to the first
boundary in the subtractive direction. At least one agreeing coordinate
vanishes and a disagreeing coordinate stays nonzero. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n Δ : ℕ} {A : Mat ℤ m n}

abbrev Active (A : Mat ℤ m n) := {u : Vec ℤ n // A *ᵥ u ≠ 0}

variable (a : (overQ A).rank = n) (x : Active A)

def good : Prop := ∀ i, 0 ≤ (A *ᵥ axis a x.val x.property) i * (A *ᵥ x.val) i

def turn : Active A :=
  if hg : good a x then x else
    ⟨shift A x.val (axis a x.val x.property),by rw [shifted]; exact survive hg⟩

theorem turn_along : Along (A *ᵥ (turn a x).val) (A *ᵥ x.val) := by
  rw [turn]
  split
  · exact ⟨fun _ h ↦ h, fun _ ↦ mul_self_nonneg _⟩
  simp only [shifted]
  exact preserve (axisOn a x.val x.property)

theorem turn_progress (h : ¬ good a x) :
    (zeros A x.val).card < (zeros A (turn a x).val).card := by
  apply card_lt_card
  refine ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(turn_along a x).1 i (mem_filter.mp hi).2⟩,?_⟩
  obtain ⟨j,hj,z⟩ := lose (axisHit a x.val x.property)
  intro hsub
  apply hj
  refine (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,?_⟩))).2
  rw [turn,dite_eq_right h]
  exact (shifted _ _ _).symm ▸ z

def inner : ℕ → Active A
  | 0 => x
  | k+1 => turn a (inner k)

theorem inner_along (k : ℕ) : Along (A *ᵥ (inner a x k).val) (A *ᵥ x.val) := by
  induction k with
  | zero => exact ⟨fun _ h ↦ h,fun _ ↦ mul_self_nonneg _⟩
  | succ k ih => exact (turn_along _ _).trans ih

theorem inner_progress (k : ℕ) :
    good a (inner a x k) ∨ k ≤ (zeros A (inner a x k).val).card := by
  induction k with
  | zero => exact .inr (Nat.zero_le _)
  | succ k ih =>
    rw [inner]
    by_cases g : good a (inner a x k)
    · left
      rwa [turn,dite_eq_left g]
    exact .inr (Nat.succ_le_of_lt ((ih.resolve_left g).trans_lt (turn_progress a _ g)))

theorem inner_done : good a (inner a x m) := by
  rcases inner_progress a x m with h|h
  · exact h
  exfalso
  let y := inner a x m
  have all : zeros A y.val = univ := eq_univ_of_card _ (le_antisymm
    (card_le_univ _) ((Fintype.card_fin _).trans_le h))
  exact y.property (funext fun i ↦
    (mem_filter.mp (show i ∈ zeros A y.val by rw [all]; exact mem_univ _)).2)

def ray := axis a (inner a x m).val (inner a x m).property

theorem rayBound (cap : ∀ f : Fin n → Fin m, (A.submatrix f id).det.natAbs ≤ Δ)
    (i : Fin m) : ((A *ᵥ ray a x) i).natAbs ≤ Δ := axisBound a _ cap _ i

theorem rayAlong : Along (A *ᵥ ray a x) (A *ᵥ x.val) :=
  Along.trans ⟨axisOn _ _ _,inner_done a x⟩ (inner_along a x m)

theorem rayHit : ∃ i, Hits (A *ᵥ x.val) (A *ᵥ ray a x) i := by
  obtain ⟨i,h⟩ := axisHit a (inner a x m).val (inner a x m).property
  have ne : (A *ᵥ ray a x) i ≠ 0 := right_ne_zero_of_mul h.ne'
  have t := rayAlong a x
  exact ⟨i,lt_of_le_of_ne (by rw [mul_comm]; exact t.2 i)
    (Ne.symm (mul_ne_zero (mt (t.1 i) ne) ne))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
